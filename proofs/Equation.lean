import HBMR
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
end HBMR
