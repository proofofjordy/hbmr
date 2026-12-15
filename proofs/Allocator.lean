import HBMR
namespace HBMR.Coding

private theorem mass (w : Nat → Nat) (r z : Nat) (hz : 0 < z) (a : List Nat) :
    let b := (a.map fun i => r * w i / z).sum
    z * b ≤ r * (a.map w).sum ∧ r * (a.map w).sum ≤ z * (b + a.length) := by
  induction a with
  | nil => simp
  | cons i a ih =>
    dsimp only at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at *
    have := Nat.div_add_mod (r*w i) z
    have := Nat.mod_lt (r*w i) hz
    omega

private theorem quota (w : Nat → Nat) (a : List Nat) (r z : Nat)
    (hz : 0 < z) (he : (a.map w).sum = z) :
    let b := (a.map fun i => r * w i / z).sum
    b ≤ r ∧ r - b ≤ a.length := by
  have h := mass w r z hz a
  rw [he, Nat.mul_comm r z] at h
  have := Nat.le_of_mul_le_mul_left h.1 hz
  have := Nat.le_of_mul_le_mul_left h.2 hz
  dsimp only
  omega

private theorem low_mass (w : Nat → Nat) (r z : Nat) (a : List Nat)
    (h : ∀ i ∈ a, r*w i < z) :
    r*(a.map w).sum + a.length ≤ a.length*z := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
    omega

private theorem sum_const (xs : List Nat) : (xs.map fun _ => 1).sum = xs.length := by
  induction xs <;> simp_all [Nat.add_comm]

private theorem sum_winners (a rank : List Nat) (base : Nat → Nat) (extra : Nat)
    (hn : a.Nodup) (hp : rank.Perm a) (he : extra ≤ a.length) :
    (a.map fun i => base i + if i ∈ rank.take extra then 1 else 0).sum =
      (a.map base).sum + extra := by
  let win := rank.take extra
  let lose := rank.drop extra
  have hs : (win ++ lose).Perm a := by
    unfold win lose
    rwa [List.take_append_drop]
  have hd := List.nodup_append.mp (hs.nodup_iff.mpr hn)
  let f := fun i => base i + if i ∈ win then 1 else 0
  have hw : (win.map f).sum = (win.map base).sum + win.length := by
    suffices ∀ xs : List Nat, xs ⊆ win → (xs.map f).sum = (xs.map base).sum + xs.length from
      this win (by intro i h; exact h)
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro hx
      have hi : i ∈ win := hx List.mem_cons_self
      specialize ih (fun _ h => hx (List.mem_cons_of_mem _ h))
      have hf : f i = base i + 1 := by simp [f,hi]
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih,hf]
      omega
  have hl : lose.map f = lose.map base := by
    apply List.map_congr_left
    intro i hi
    have h : i ∉ win := fun h => hd.2.2 i h i hi rfl
    simp [f,h]
  have hwlen : win.length = extra := by rw [show win = _ from rfl, List.length_take,hp.length_eq,Nat.min_eq_left he]
  change (a.map f).sum = _
  rw [← (hs.map f).sum_nat, ← (hs.map base).sum_nat,
    List.map_append,List.map_append,List.sum_append,List.sum_append, hw,hl,hwlen]
  omega

private theorem finish_row (n r : Nat) (a retired rank : List Nat) (base : Nat → Nat)
    (hp : (a ++ retired).Perm (List.range n)) (hs : rank.Perm a)
    (hb : ∀ i ∈ a, 0 < base i)
    (hq : (a.map base).sum ≤ r ∧ r - (a.map base).sum ≤ a.length) :
    let win := rank.take (r - (a.map base).sum)
    let fs := (List.range n).map fun i =>
      if i ∈ a then base i + (if i ∈ win then 1 else 0) else 1
    fs.sum = r + retired.length ∧ fs.length = n ∧ 0 ∉ fs := by
  intro win fs
  let g := fun i => base i + if i ∈ win then 1 else 0
  let f := fun i => if i ∈ a then g i else 1
  have hd := List.nodup_append.mp (hp.nodup_iff.mpr List.nodup_range)
  have ha : a.map f = a.map g := List.map_congr_left fun i hi => ite_eq_left hi
  have hr : retired.map f = retired.map fun _ => 1 := by
    apply List.map_congr_left
    intro i hi
    exact ite_eq_right fun h => hd.2.2 i h i hi rfl
  refine ⟨?_, by simp [fs], ?_⟩
  · change ((List.range n).map f).sum = _
    rw [← (hp.map f).sum_nat,List.map_append,List.sum_append,ha,hr,sum_const]
    have h : (a.map g).sum = (a.map base).sum + (r - (a.map base).sum) :=
      sum_winners a rank base _ hd.1 hs hq.2
    omega
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    split at hi
    · rename_i hh
      have := hb i hh
      omega
    · contradiction

private theorem alloc_ok (ws : List Nat) (fuel r : Nat) (a retired : List Nat)
    (hp : (a ++ retired).Perm (List.range ws.length))
    (hf : a.length < fuel) (hr : a.length ≤ r)
    (hz : 0 < (a.map fun i => ws.getD i 0).sum) :
    let fs := allocate ws fuel a r
    fs.sum = r + retired.length ∧ fs.length = ws.length ∧ 0 ∉ fs := by
  induction fuel generalizing r a retired with
  | zero => omega
  | succ fuel ih =>
    let w := fun i => ws.getD i 0
    let z := (a.map w).sum
    let pred := fun i => decide (r * w i < z)
    let low := a.filter pred
    let high := a.filter fun i => decide (i ∉ low)
    change 0 < z at hz
    rw [allocate]
    dsimp only
    split
    · rename_i he
      change low = [] at he
      have hb : ∀ i ∈ a, 0 < r * w i / z := by
        intro i hi
        apply Nat.div_pos _ hz
        have hh := List.filter_eq_nil_iff.mp he i hi
        simpa [pred] using hh
      exact finish_row ws.length r a retired _ _ hp (List.mergeSort_perm _ _) hb
        (quota w a r z hz rfl)
    · rename_i he
      change low ≠ [] at he
      have hs : (high ++ low).Perm a := by
        have hh : high = a.filter (fun i => !(pred i)) := by
          apply List.filter_congr
          intro i hi
          simp [low, hi]
        rw [hh]
        exact List.perm_append_comm.trans (List.filter_append_perm pred a)
      have hl := hs.length_eq
      rw [List.length_append] at hl
      have hn : 0 < low.length := List.length_pos_iff.mpr he
      have hh : 0 < (high.map w).sum := by
        have h1 := low_mass w r z low (by
          intro i hi
          exact of_decide_eq_true (List.mem_filter.mp hi).2)
        have h2 := (hs.map w).sum_nat
        rw [List.map_append,List.sum_append] at h2
        change _ = z at h2
        have h3 := Nat.mul_le_mul_right z (show low.length ≤ r by omega)
        by_cases h : 0 < (high.map w).sum
        · exact h
        rw [show (low.map w).sum = z by omega] at h1
        omega
      have hp' : (high ++ (low ++ retired)).Perm (List.range ws.length) := by
        rw [← List.append_assoc]
        exact (hs.append_right _).trans hp
      have res := ih (r-low.length) high (low ++ retired) hp' (by omega) (by omega) hh
      rw [show r + retired.length = r-low.length + (low ++ retired).length by
        rw [List.length_append]; omega]
      exact res

theorem rowFor_success (ws : List Nat) (total : Nat)
    (hz : 0 < ws.sum) (hr : ws.length ≤ total) :
    ∃ row, rowFor total ws = some row ∧ row.length = ws.length ∧ row.sum = total ∧
      ∀ f ∈ row, 0 < f := by
  have he : ((List.range ws.length).map fun i => ws.getD i 0) = ws := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getD, h₂]
  have h := alloc_ok ws (ws.length+1) total (List.range ws.length) []
    (by simp) (by simp) (by simpa using hr) (by rw [he]; exact hz)
  dsimp only [List.length_nil,Nat.add_zero] at h
  have hok : rowFor total ws = some (allocate ws (ws.length+1) (List.range ws.length) total) :=
    ite_eq_left h
  exact ⟨_,hok,h.2.1,h.1,(cdf_valid hok).2.2⟩
end HBMR.Coding
