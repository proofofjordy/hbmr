import Allocator

namespace HBMR.Coding

private def values (p : Profile) :=
  weightsAux (seed p * seed p / scale) 6144 scale (seed p)

-- Check one endpoint with kernel reduction. A zero can never become positive.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem endpoint (p : Profile) : 0 < ((values p)[1536]?).getD 0 := by
  cases p <;> decide +kernel

private theorem weights_array (p : Profile) : weights p = (values p).toArray := by
  cases p <;> rfl

private theorem coeff_eq (p : Profile) : coeffRow p =
    rowFor 65536 (((List.range 2049).map fun (i : Nat) =>
      (weights p)[((i : Int) - 1024).natAbs]?.getD 0) ++ [0]) := by
  cases p <;> rfl

private theorem earlier (z k w r i j : Nat) (h : i ≤ j)
    (hj : 0 < ((weightsAux z k w r)[j]?).getD 0) :
    0 < ((weightsAux z k w r)[i]?).getD 0 := by
  induction k generalizing i j w r with
  | zero =>
    cases j with
    | zero => rwa [show i = 0 by omega]
    | succ j => simp [weightsAux] at hj
  | succ k ih =>
    cases j with
    | zero => rwa [show i = 0 by omega]
    | succ j =>
      rw [weightsAux,List.getElem?_cons_succ] at hj
      cases i with
      | succ i =>
        rw [weightsAux,List.getElem?_cons_succ]
        exact ih _ _ i j (by omega) hj
      | zero =>
        have hw := ih _ _ 0 j (by omega) hj
        have hn : w ≠ 0 := by
          intro e
          subst w
          cases k <;> simp [weightsAux] at hw
        simp [weightsAux, Nat.pos_of_ne_zero hn]

theorem weight_pos (p : Profile) (i : Nat) (h : i ≤ 1536) :
    0 < ((weights p)[i]?).getD 0 := by
  rw [weights_array, List.getElem?_toArray]
  exact earlier _ _ _ _ i 1536 h (endpoint p)

-- q = 1 + 12288. The four grids share every fourth-circle point.
private theorem quarter (m : Mode) (j : Nat) (hj : j < 4) :
    ∃ i, i < m.levels ∧ grid m i = (j : Int) * 3072 := by
  refine ⟨j * (m.levels / 4), ?_, ?_⟩
  · cases m <;> simp [Mode.levels, Mode.bits, Mode.tag] <;> omega
  · cases m <;> simp [grid, Mode.levels, Mode.bits, Mode.tag] <;> omega

theorem grid_close (m : Mode) (u : Int) :
    ∃ i, i < m.levels ∧ (center (grid m i - u)).natAbs ≤ 1536 := by
  have near : ∃ j : Nat, j < 4 ∧ (center ((j : Int)*3072-u)).natAbs ≤ 1536 := by
    unfold center
    by_cases a : u % 12289 ≤ 1536 ∨ 10753 ≤ u % 12289
    · exact ⟨0, by decide, by omega⟩
    by_cases b : u % 12289 ≤ 4608
    · exact ⟨1, by decide, by omega⟩
    by_cases c : u % 12289 ≤ 7680
    · exact ⟨2, by decide, by omega⟩
    exact ⟨3, by decide, by omega⟩
  obtain ⟨j,hj,h⟩ := near
  obtain ⟨i,hi,e⟩ := quarter m j hj
  exact ⟨i,hi,by rwa [e]⟩

private theorem mass_pos (ws : List Nat) (a : Nat) (ha : a ∈ ws) (hp : 0 < a) :
    0 < ws.sum := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with e | h
    · omega
    · have := ih h
      omega

def Row (M n : Nat) (row : List Nat) :=
  row.length = n ∧ row.sum = M ∧ ∀ f ∈ row, 0 < f

theorem coeff_ready (p : Profile) : ∃ row, coeffRow p = some row ∧ Row 65536 2050 row := by
  rw [coeff_eq]
  let w := fun (i : Nat) => (weights p)[((i : Int)-1024).natAbs]?.getD 0
  let ws := (List.range 2049).map w ++ [0]
  have hl : ws.length = 2050 := by simp [ws]
  have hm : 0 < ws.sum := by
    apply mass_pos ws (w 1024)
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by decide)))
    · exact weight_pos p _ (by decide)
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := rowFor_success ws 65536 hm (by omega)
  exact ⟨r,hr,h₁.trans hl,h₂,h₃⟩

theorem hint_ready (p : Profile) (m : Mode) (u : Int) :
    ∃ row, hintRow p m u = some row ∧ Row 4096 m.levels row := by
  let w := fun i => (weights p)[(center (grid m i-u)).natAbs]?.getD 0
  let ws := (List.range m.levels).map w
  have hl : ws.length = m.levels := by simp [ws]
  obtain ⟨i,hi,h⟩ := grid_close m u
  have hm : 0 < ws.sum :=
    mass_pos ws (w i) (List.mem_map_of_mem (List.mem_range.mpr hi)) (weight_pos p _ h)
  have hb : m.levels ≤ 4096 := by cases m <;> decide
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := rowFor_success ws 4096 hm (by omega)
  exact ⟨r,hr,h₁.trans hl,h₂,h₃⟩

theorem interval_ready {M n j : Nat} {row : List Nat} (hr : Row M n row)
    (hm : M = 4096 ∨ M = 65536) (hj : j < n) :
    ∃ i, intervalAt M row j = some i := by
  have hj' : j < row.length := hr.1.symm ▸ hj
  have hget : row.getD j 0 = row[j] := by simp [List.getD,hj']
  have hs := congrArg List.sum (List.take_append_drop j row)
  rw [List.sum_append, List.drop_eq_getElem_cons hj', List.sum_cons, hr.2.1] at hs
  have hf := hr.2.2 row[j] (List.getElem_mem hj')
  unfold intervalAt
  dsimp only
  rw [hget, ite_eq_left (show Allowed _ from ⟨Or.inr hm,hf,by dsimp; omega⟩)]
  exact ⟨_,rfl⟩
end HBMR.Coding
