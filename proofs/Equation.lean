import Transcript
namespace HBMR

private theorem remask (a d : Coeffs) (h : a.length ≤ d.length) :
    unmask d (observed a d) = a.map residue := by
  apply List.ext_getElem
  · simp only [unmask, observed, List.length_zipWith, List.length_map]; omega
  · intro i h₁ h₂
    simp only [unmask, observed, List.getElem_zipWith, List.getElem_map]
    unfold residue
    omega

private theorem remask_tail (xs v d : Coeffs)
    (hx : xs.length = v.length) (hd : v.length ≤ d.length) :
    unmask d (unmask (observed v d) xs) = unmask xs v := by
  apply List.ext_getElem
  · simp only [unmask, observed, List.length_zipWith]; omega
  · intro i h₁ h₂
    simp only [unmask, observed, List.getElem_zipWith]
    unfold residue
    omega

private theorem split_sum (pre tail v : Coeffs) (t : Nat) (hp : pre.length = t)
    (hv : t ≤ v.length) :
    unmask (pre ++ tail) v = unmask pre v ++ unmask tail (v.drop t) := by
  have h : unmask pre (v.take t) = unmask pre v := by
    apply List.ext_getElem
    · simp only [unmask, List.length_zipWith, List.length_take]; omega
    · intro i h₁ h₂
      simp only [unmask, List.getElem_zipWith, List.getElem_take]
  calc
    _ = unmask (pre ++ tail) (v.take t ++ v.drop t) := by rw [List.take_append_drop]
    _ = unmask pre (v.take t) ++ unmask tail (v.drop t) :=
      List.zipWith_append (by rw [List.length_take]; omega)
    _ = _ := by rw [h]

private theorem reassemble (w v mask tail : Coeffs) (l g : Nat)
    (hw : w.length = l + g) (ht : tail.length = v.length)
    (hm : g + v.length ≤ mask.length) (hr : w.map residue = w) :
    w ++ unmask tail v = w.take l ++ unmask mask
      (observed (w.drop l) (mask.take g) ++
       unmask (observed v (mask.drop g)) tail) := by
  have ha : (w.drop l).length = (mask.take g).length := by
    rw [List.length_drop, List.length_take]; omega
  have hb : (mask.take g).length =
      (observed (w.drop l) (mask.take g)).length := by
    simp [observed, ha]
  have hc : (w.drop l).map residue = w.drop l := by rw [List.map_drop, hr]
  have hd : v.length ≤ (mask.drop g).length := by rw [List.length_drop]; omega
  have split (a b : Coeffs) (h : (mask.take g).length = a.length) :
      unmask mask (a ++ b) = unmask (mask.take g) a ++ unmask (mask.drop g) b := by
    conv => lhs; rw [← List.take_append_drop g mask]
    exact List.zipWith_append h
  rw [split _ _ hb, remask _ _ (Nat.le_of_eq ha), hc, remask_tail _ _ _ ht hd,
    ← List.append_assoc, List.take_append_drop]

/-- Equality of lists of residues is coefficient-wise equality modulo q.
    No length or randomness assumption on the oracle is needed. -/
theorem valid_equation {o : Oracle} {c : Context} {w : Witness} (h : MRMValid o c w) :
    unmask (w.sig.front.pre ++ w.sig.tail) (mul c.profile.n c.h w.sig.front.s2) =
      target o c w.message (view o c w.sig.front).rho := by
  obtain ⟨_, hp, _, ht, _, _, hg, hu, hm, hh⟩ := h
  let p := c.profile
  let v := mul p.n c.h w.sig.front.s2
  let a := unmask w.sig.front.pre v
  let d := hash2 o p (a.take p.lam)
  have dim := p.dimensions
  have hv : v.length = p.n := by simp [v, mul]
  have ha : a.length = p.t := by
    change w.sig.front.pre.length = p.t at hp
    simp only [a, unmask, List.length_zipWith, hp, hv]; omega
  have hr : a.map residue = a := by
    simp only [a, unmask, List.map_zipWith]
    congr 1
    funext x y
    unfold residue
    omega
  change (observed (v.drop p.t) (d.drop p.gam)).length = p.d at hu
  change (observed (a.drop p.lam) (d.take p.gam)).length = p.gam at hg
  simp only [observed, List.length_zipWith, List.length_take, List.length_drop] at hu hg
  unfold target
  dsimp only
  rw [hh, ← hm, split_sum _ _ _ p.t hp (by change p.t ≤ v.length; omega)]
  apply reassemble a (v.drop p.t) d w.sig.tail p.lam p.gam ha _ _ hr
  · change w.sig.tail.length = p.d at ht
    rw [List.length_drop]; omega
  · rw [List.length_drop]; omega

theorem wire_equation {o : Oracle} {c : Context} {bs : Bytes} {w : Witness}
    (h : verifyWire o c bs = some w) :
    unmask (w.sig.front.pre ++ w.sig.tail) (mul c.profile.n c.h w.sig.front.s2) =
      target o c w.message (view o c w.sig.front).rho :=
  valid_equation (wire_sound h)

/-- The reverse direction only needs the oracle's output length contract. -/
def Oracle.Sized (o : Oracle) := ∀ n bs, (o.point n bs).length = n

/-- Signing-side contract. Includes the wire bound and shape checks but no
    predicates about recovery, tokenization, or the parser. -/
def Preimage (o : Oracle) (c : Context) (w : Witness) (rho : Coeffs) : Prop :=
  let p := c.profile
  w.message.body.length ≤ 65535 ∧ w.sig.front.pre.length = p.t ∧
  w.sig.front.s2.length = p.n ∧ w.sig.tail.length = p.d ∧
  w.sig.energy ≤ p.limit ∧ rho.length = p.gam ∧ Canonical rho ∧
  unmask (w.sig.front.pre ++ w.sig.tail) (mul p.n c.h w.sig.front.s2) =
    target o c w.message rho

private theorem residue_map (xs : Coeffs) (h : Canonical xs) : xs.map residue = xs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map]
  have := h _ (List.getElem_mem hj)
  unfold residue
  omega

theorem grid_canonical (m : Mode) (n : Nat) (bs : List Bool) :
    Canonical ((Bits.chop m.bits n bs).map (grid m)) := by
  rw [Canonical,List.forall_mem_map]
  intro i hi
  have h : i < m.levels := chop_bound _ _ _ i hi
  have hp : 0 < m.levels := by cases m <;> decide
  have hb : i*12289 / m.levels < 12289 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm 12289]; exact Nat.mul_lt_mul_of_pos_right h (by decide))
  unfold grid
  exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr hb⟩

theorem msg1_canonical (p : Profile) (x : Message) : Canonical (msg1 p x) :=
  grid_canonical x.mode _ _

private theorem sub_mask (d xs : Coeffs) (hl : d.length = xs.length)
    (hc : Canonical xs) : observed (unmask d xs) d = xs := by
  conv => rhs; rw [← residue_map xs hc]
  apply List.ext_getElem
  · simp [observed,unmask,hl]
  · intro i h₁ h₂
    simp only [observed,unmask,List.getElem_zipWith,List.getElem_map]
    unfold residue
    omega

theorem recover_tail (d msg v tail : Coeffs) (hc : Canonical msg)
    (h : unmask tail v = unmask d msg) (hd : d.length = msg.length) :
    unmask (observed v d) tail = msg := by
  rw [← sub_mask d msg hd hc, ← h]
  apply List.ext_getElem
  · simp only [observed,unmask,List.length_zipWith]; omega
  · intro i h₁ h₂
    simp only [observed,unmask,List.getElem_zipWith]
    unfold residue
    omega

private theorem recover_blocks (l g : Nat) (a v tail mask y rho msg : Coeffs)
    (ha : a.length = l+g) (hy : y.length = l) (hr : rho.length = g)
    (hm : mask.length = g + msg.length)
    (cr : Canonical rho) (cm : Canonical msg)
    (h : a ++ unmask tail v = y ++ unmask mask (rho ++ msg)) :
    a.take l = y ∧ observed (a.drop l) (mask.take g) = rho ∧
    unmask (observed v (mask.drop g)) tail = msg := by
  have hd : (mask.take g).length = rho.length := by rw [List.length_take]; omega
  have he : unmask mask (rho ++ msg) =
      unmask (mask.take g) rho ++ unmask (mask.drop g) msg := by
    conv => lhs; rw [← List.take_append_drop g mask]
    exact List.zipWith_append hd
  rw [he,← List.append_assoc] at h
  obtain ⟨h₁,h₂⟩ := List.append_inj h (by
    simp only [List.length_append,unmask,List.length_zipWith,hd]
    omega)
  rw [h₁,List.take_left' hy,List.drop_left' hy,sub_mask _ _ hd cr]
  exact ⟨rfl,rfl,recover_tail _ _ _ _ cm h₂ (by rw [List.length_drop]; omega)⟩

theorem preimage_valid {o : Oracle} {c : Context} {w : Witness} {rho : Coeffs}
    (ho : o.Sized) (h : Preimage o c w rho) :
    MRMValid o c w ∧ (view o c w.sig.front).rho = rho := by
  obtain ⟨hb,hp,hs,ht,hn,hr,cr,he⟩ := h
  let p := c.profile
  let v := mul p.n c.h w.sig.front.s2
  let a := unmask w.sig.front.pre v
  let msg := msg1 p w.message
  let y := hash1 o p rho msg (msg2 c w.message)
  let mask := hash2 o p y
  change w.sig.front.pre.length = p.t at hp
  change rho.length = p.gam at hr
  have dim := p.dimensions
  have hv : v.length = p.n := by simp [v,mul]
  have ha : a.length = p.t := by simp only [a,unmask,List.length_zipWith,hp,hv]; omega
  have hy : y.length = p.lam := ho _ _
  have hm : msg.length = p.d := by simp [msg,msg1,Message.b,symbols,Bits.chop_length]
  have hd : mask.length = p.n-p.lam := ho _ _
  have ht' : p.t = p.lam+p.gam := rfl
  rw [split_sum _ _ _ p.t hp (show p.t ≤ v.length by omega)] at he
  obtain ⟨ey,er,em⟩ := recover_blocks p.lam p.gam a (v.drop p.t) w.sig.tail mask y rho msg
    ha hy hr (by omega) cr (msg1_canonical _ _) he
  have ec : (view o c w.sig.front).c1 = y := ey
  have es : (view o c w.sig.front).rho = rho := by
    change observed (a.drop p.lam) ((hash2 o p (a.take p.lam)).take p.gam) = rho
    rw [ey]; exact er
  have eu : (view o c w.sig.front).u = observed (v.drop p.t) (mask.drop p.gam) := by
    change observed (v.drop p.t) ((hash2 o p (a.take p.lam)).drop p.gam) = _
    rw [ey]
  refine ⟨⟨hb,hp,hs,ht,hn,?_,?_,?_,?_,?_⟩,es⟩
  · rw [ec]; exact hy
  · rw [es]; exact hr
  · rw [eu]
    change (observed _ _).length = p.d
    simp only [observed,List.length_zipWith,List.length_drop]
    omega
  · rw [eu]; exact em
  · rw [es,ec]

theorem valid_preimage {o : Oracle} {c : Context} {w : Witness} (h : MRMValid o c w) :
    Preimage o c w (view o c w.sig.front).rho := by
  have eq := valid_equation h
  obtain ⟨hb,hp,hs,ht,hn,_,hr,_⟩ := h
  refine ⟨hb,hp,hs,ht,hn,hr,?_,eq⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [view,List.getElem_zipWith,residue]
  omega

theorem valid_iff_preimage {o : Oracle} {c : Context} {w : Witness} (ho : o.Sized) :
    MRMValid o c w ↔ ∃ rho, Preimage o c w rho :=
  ⟨fun h => ⟨_,valid_preimage h⟩,fun ⟨_,h⟩ => (preimage_valid ho h).1⟩
end HBMR
