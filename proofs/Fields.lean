import Paths
import Transcript
import Stream

namespace HBMR.Coding

-- The optional fields are specified here at a fixed parsed record.
def hintRead (p : Profile) (m : Mode) (u : Coeffs) :
    Option (List Nat) → State → State → Prop
  | none, s, t => s = t
  | some b, s, t => u.length = p.d ∧ readHint p m u s = some (b,t)

def indexRead (p : Profile) : Option Nat → State → State → Prop
  | none, s, t => s = t
  | some j, s, t => readIndex p s = some (j,t)

def hintTrace (p : Profile) (m : Mode) (u : Coeffs) :
    Option (List Nat) → Option (List Interval)
  | none => some []
  | some b => hintTokens p m u b

def indexTrace : Option Nat → List Interval
  | none => []
  | some j => (u2 j).map byteInterval

structure Segment (reads : State → State → Prop) (ts : List Interval) : Prop where
  forward : ∀ t, Normal t → Normal (put ts t) ∧ reads (put ts t) t
  backward : ∀ s t, Normal s → reads s t → Normal t ∧ s = put ts t

private theorem empty_segment : Segment (fun s t => s = t) [] :=
  ⟨fun _ hn => ⟨hn,rfl⟩,fun _ _ hn e => ⟨e ▸ hn,e⟩⟩

private theorem hint_segment {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w) :
    let r := mkRecord c.profile w
    let u := (view o c r.front).u
    ∃ hs, hintTrace c.profile r.mode u r.hint = some hs ∧
      Segment (hintRead c.profile r.mode u r.hint) hs := by
  dsimp only [mkRecord,makeHint]
  have hu := hv.2.2.2.2.2.2.2.1
  split
  · exact ⟨[],rfl,empty_segment⟩
  · obtain ⟨ts,he,ht⟩ := hint_path c.profile w.message.mode (view o c w.sig.front).u
      (w.message.b c.profile) (by rw [hu]; exact (Bits.chop_length _ _ _).symm)
      (chop_bound _ _ _)
    refine ⟨ts,he,?_,?_⟩
    · intro t hn
      have h := ht.forward t hn
      exact ⟨h.1,hu,h.2⟩
    · intro s t hn h
      exact ht.backward s t hn h.2

private theorem index_segment {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w) :
    let r := mkRecord c.profile w
    Segment (indexRead c.profile r.liftAt) (indexTrace r.liftAt) := by
  dsimp only [mkRecord]
  cases h : liftIndex w.sig.tail with
  | none => exact empty_segment
  | some j =>
    have hj := liftIndex_range _ _ h
    rw [hv.2.2.2.1] at hj
    have path := index_path _ _ hj
    exact ⟨path.forward,path.backward⟩

def fields (o : Oracle) (c : Context) (r : Record) (start : State) : Prop :=
  Normal start ∧ ∃ row t s v,
    coeffRow c.profile = some row ∧
    readMany (readOne c.profile row) c.profile.n start = some (r.front.s2,t) ∧
    readMany (readOne c.profile row) c.profile.t t = some (r.front.pre,s) ∧
    hintRead c.profile r.mode (view o c r.front).u r.hint s v ∧
    indexRead c.profile r.liftAt v ⟨L,[]⟩

private theorem tokens_eq {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w)
    {row : List Nat} {cs ds : List (List Interval)} {hs : List Interval}
    (hr : coeffRow c.profile = some row)
    (ha : w.sig.front.s2.mapM (coeffTokens c.profile row) = some cs)
    (hb : w.sig.front.pre.mapM (coeffTokens c.profile row) = some ds)
    (hh : hintTrace c.profile w.message.mode (view o c w.sig.front).u
      (mkRecord c.profile w).hint = some hs) :
    tokens c.profile w = some (cs.flatten ++ ds.flatten ++ hs ++ indexTrace (liftIndex w.sig.tail)) := by
  unfold tokens
  dsimp only
  rw [hr]
  simp only [bind,Option.bind_some,show (mkRecord c.profile w).front = w.sig.front from rfl,
    List.mapM_append,ha,hb,pure,List.flatten_append,observations_agree hv]
  cases e : (mkRecord c.profile w).hint <;> rw [e] at hh
  · cases hh
    cases he : liftIndex w.sig.tail <;> simp [mkRecord,he,indexTrace]
  · rw [hintTrace] at hh
    simp only [show (mkRecord c.profile w).mode = w.message.mode from rfl,hh,Option.bind_some]
    cases he : liftIndex w.sig.tail <;> simp [mkRecord,he,indexTrace]

theorem fields_exact {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w) :
    ∃ ts, tokens c.profile w = some ts ∧
      ∀ s, fields o c (mkRecord c.profile w) s ↔ s = emit ts := by
  obtain ⟨row,hr,hrow⟩ := coeff_ready c.profile
  have hn := valid_energy hv
  unfold Signature.energy at hn
  obtain ⟨cs,hc,pc⟩ := many_path c.profile hrow w.sig.front.s2
    (coeff_le_of_normSq c.profile _ (by omega))
  obtain ⟨ds,hd,pd⟩ := many_path c.profile hrow w.sig.front.pre
    (coeff_le_of_normSq c.profile _ (by omega))
  rw [hv.2.2.1] at pc
  rw [hv.2.1] at pd
  obtain ⟨hs,hh,ph⟩ := hint_segment hv
  have pl := index_segment hv
  refine ⟨_,tokens_eq hv hr hc hd hh,?_⟩
  intro s
  rw [← put_emit,put_append,put_append,put_append]
  constructor
  · rintro ⟨hn,row',t,u,v,hr',ha,hb,hg,hi⟩
    rw [hr] at hr'
    cases hr'
    obtain ⟨nt,et⟩ := pc.backward _ _ hn ha
    obtain ⟨nu,eu⟩ := pd.backward _ _ nt hb
    obtain ⟨nv,ev⟩ := ph.backward _ _ nu hg
    have ei := (pl.backward _ _ nv hi).2
    rw [et,eu,ev,ei]
    rfl
  · intro e
    obtain ⟨nv,hv'⟩ := pl.forward ⟨L,[]⟩ (by unfold Normal L; decide)
    obtain ⟨nu,hu⟩ := ph.forward _ nv
    obtain ⟨nt,ht⟩ := pd.forward _ nu
    obtain ⟨ns,h⟩ := pc.forward _ nt
    rw [e]
    exact ⟨ns,row,_,_,_,hr,h,ht,hu,hv'⟩

theorem tokens_total {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w) :
    ∃ ts, tokens c.profile w = some ts ∧ 4 + (emit ts).bytes.length ≤ c.profile.streamMax := by
  obtain ⟨ts,ht,_⟩ := fields_exact hv
  exact ⟨ts,ht,stream_guard hv ht⟩
end HBMR.Coding
