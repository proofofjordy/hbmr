import HBMR
namespace HBMR.Coding

private theorem map_count {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; simp [← h]
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,zs,hz,rfl⟩ := h
    simp [ih zs hz]

private theorem coeff_count (p : Profile) (row : List Nat) (x : Int) (ts : List Interval)
    (h : coeffTokens p row x = some ts) : ts.length ≤ 3 := by
  by_cases hx : x.natAbs ≤ p.bound
  · cases e : coeffCode p x <;>
      simp [coeffTokens,hx,guard,e,bind,pure,Option.bind_eq_some_iff] at h <;>
      obtain ⟨_,_,rfl⟩ := h <;> simp
  · simp [coeffTokens,hx,guard,failure] at h

private theorem coeffs_count (p : Profile) (row : List Nat) (xs : Coeffs)
    (ys : List (List Interval)) (h : xs.mapM (coeffTokens p row) = some ys) :
    ys.flatten.length ≤ 3*xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨t,ht,zs,hz,rfl⟩ := h
    have := coeff_count p row x t ht
    have := ih zs hz
    rw [List.flatten_cons,List.length_append,List.length_cons]
    omega

private theorem hint_count (p : Profile) (m : Mode) (u : Coeffs) (b : List Nat)
    (ts : List Interval) (h : hintTokens p m u b = some ts) : ts.length ≤ u.length := by
  by_cases hx : u.length = b.length
  · simp only [hintTokens,guard,ite_eq_left hx,pure,bind,Option.bind_some] at h
    rw [map_count _ _ _ h, List.length_zip]
    omega
  · simp [hintTokens,guard,hx,failure] at h

theorem tokens_bound {c : Context} {o : Oracle} {w : Witness} {ts : List Interval}
    (hv : MRMValid o c w) (ht : tokens c.profile w = some ts) :
    ts.length ≤ 3 * (c.profile.n + c.profile.t) + c.profile.d + 2 * c.profile.tag := by
  have hn := valid_tail hv
  obtain ⟨_,hp,hs,hd,_⟩ := hv
  unfold tokens at ht
  dsimp only at ht
  obtain ⟨row,_,ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨cs,hc,ht⟩ := Option.bind_eq_some_iff.mp ht
  have hc' := coeffs_count _ _ _ _ hc
  simp only [mkRecord,List.length_append,hp,hs] at hc'
  have hl : (match (mkRecord c.profile w).liftAt with
    | none => []
    | some j => (u2 j).map byteInterval).length ≤ 2 * c.profile.tag := by
    simp only [mkRecord]
    cases e : c.profile with
    | f512 => rw [e] at hn; rw [no_lift_512 _ hn]; decide
    | f1024 => cases liftIndex w.sig.tail <;> simp [u2, Profile.tag]
  split at ht
  · cases ht
    rw [List.length_append,List.length_append,List.length_nil]
    exact Nat.add_le_add (Nat.add_le_add hc' (Nat.zero_le _)) hl
  · obtain ⟨hs',hh,ht⟩ := Option.bind_eq_some_iff.mp ht
    have h := hint_count _ _ _ _ _ hh
    simp only [observed,List.length_zipWith,hd] at h
    cases ht
    rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add hc' (by omega)) hl

theorem stream_guard {c : Context} {o : Oracle} {w : Witness} {ts : List Interval}
    (hv : MRMValid o c w) (ht : tokens c.profile w = some ts) :
    4 + (emit ts).bytes.length ≤ c.profile.streamMax :=
  stream_size_bound _ _ (tokens_bound hv ht)
end HBMR.Coding
