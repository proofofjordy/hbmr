import HBMR
namespace HBMR.Coding

-- Recover both the exact byte list and its cursor. An empty pull cannot
-- rescue an underflow because the reader requires a normal result.
private theorem undo_refill (s : State) (t : Nat) (h : t ≤ s.x ∧ s.x < 256*t)
    (hn : Normal (refill s)) : reduceState t (refill s) = s := by
  by_cases h0 : L ≤ s.x
  · rw [refill, ite_eq_left h0, reduceState, ite_eq_left h.2]
  rw [refill, ite_eq_right h0] at hn ⊢
  rcases s with ⟨x, _ | ⟨⟨b,hb⟩, bs⟩⟩
  · change ¬ L ≤ x at h0
    split at hn <;> exact False.elim (h0 hn.1)
  · have one : spill (pull ⟨x,⟨b,hb⟩ :: bs⟩) = ⟨x,⟨b,hb⟩ :: bs⟩ := by
      simp only [spill,pull,oct,State.mk.injEq,List.cons.injEq,Fin.mk.injEq]
      exact ⟨by omega,by omega,trivial⟩
    have lt : ¬ (pull ⟨x,⟨b,hb⟩ :: bs⟩).x < 256*t := by
      simp only [pull] at *
      omega
    by_cases h1 : L ≤ (pull ⟨x,⟨b,hb⟩ :: bs⟩).x
    · rw [ite_eq_left h1,reduceState, ite_eq_right lt, one, ite_eq_left h.2]
    · rw [ite_eq_right h1] at hn ⊢
      cases bs with
      | nil =>
        simp only [pull,Normal] at hn h1
        omega
      | cons c cs =>
        have two : spill (pull (pull ⟨x,⟨b,hb⟩ :: c :: cs⟩)) =
            pull ⟨x,⟨b,hb⟩ :: c :: cs⟩ := by
          simp only [spill,pull,oct,State.mk.injEq,List.cons.injEq]
          have := c.isLt
          exact ⟨by omega,Fin.ext (by simp),trivial⟩
        have lt2 : ¬ (pull (pull ⟨x,⟨b,hb⟩ :: c :: cs⟩)).x < 256*t := by
          simp only [pull] at *
          omega
        rw [reduceState,ite_eq_right lt2,two,ite_eq_right lt,one]

theorem push_pop (i : Interval) (hi : Allowed i) (s : State) (hs : Normal s)
    (slot : i.start ≤ s.x % i.total ∧ s.x % i.total < i.start + i.freq)
    (hn : Normal (pop i s)) : push i (pop i s) = s := by
  let r := s.x % i.total - i.start
  have hr : r < i.freq := by unfold r; omega
  have hu : undo i s.x = i.freq * (s.x / i.total) + r := by unfold undo r; omega
  have hx : update i (undo i s.x) = s.x := by
    rw [hu,update,Nat.mul_add_div hi.2.1,Nat.div_eq_of_lt hr,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hr,show r + i.start = s.x % i.total by unfold r; omega,
      Nat.div_add_mod]
  have bounds : L / i.total ≤ s.x / i.total ∧ s.x / i.total < 256*(L / i.total) := by
    unfold Normal L at hs
    rcases hi.1 with e | e | e <;> rw [e] <;> unfold L <;> omega
  have hh : cut i ≤ undo i s.x ∧ undo i s.x < 256 * cut i := by
    rw [hu,cut,Nat.mul_comm (L / i.total),← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm _ i.freq]
    have h₁ := Nat.mul_le_mul_left i.freq bounds.1
    have h₂ := Nat.mul_le_mul_left i.freq bounds.2
    rw [Nat.mul_succ] at h₂
    omega
  unfold push pop
  rw [undo_refill _ _ hh hn]
  simp [hx]

theorem found_interval (row : List Nat) (j v : Nat) (h : findSlot v row = some j) :
    (row.take j).sum ≤ v ∧ v < (row.take j).sum + row.getD j 0 := by
  induction row generalizing j v with
  | nil => contradiction
  | cons f fs ih =>
    rw [findSlot] at h
    split at h
    · cases h
      simp_all [List.getD]
    · obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih k _ hk
      simp only [List.take_succ_cons,List.sum_cons,List.getD,List.getElem?_cons_succ] at *
      omega

theorem uniform_allowed (b : Byte) : Allowed (byteInterval b) := by
  have := b.isLt
  simp [Allowed, byteInterval] <;> omega

theorem symbol_back {M : Nat} {row : List Nat} {s t : State} {j : Nat}
    (hs : Normal s) (h : readSymbol M row s = some (j,t)) :
    Normal t ∧ ∃ i, intervalAt M row j = some i ∧ s = push i t := by
  unfold readSymbol at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,he,h⟩ := Option.bind_eq_some_iff.mp h
  have hn : Normal (pop i s) := by
    by_cases hn : Normal (pop i s)
    · exact hn
    · unfold Normal at hn
      simp [guard,hn,failure] at h
  have h₁ := hn
  unfold Normal at h₁
  simp only [guard,ite_eq_left h₁,pure,bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨hv,ht,hp,hf⟩ := interval_spec he
  have hslot := found_interval _ _ _ ha
  exact ⟨hn,i,he,(push_pop i hv s hs (by rw [ht,hp,hf]; exact hslot) hn).symm⟩

theorem uniform_back {s t : State} {b : Byte}
    (hs : Normal s) (h : readUniform s = some (b,t)) :
    Normal t ∧ s = push (byteInterval b) t := by
  let i := byteInterval (oct s.x)
  have hn : Normal (pop i s) := by
    by_cases hn : Normal (pop i s)
    · exact hn
    · unfold Normal i at hn
      simp [readUniform,guard,hn,failure] at h
  have h₁ := hn
  unfold Normal i at h₁
  simp only [readUniform,guard,ite_eq_left h₁,pure,bind,Option.bind_some,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨hn,(push_pop i (uniform_allowed _) s hs (by simp [i,byteInterval,oct]) hn).symm⟩

abbrev Reader (α : Type) := State → Option (α × State)
def put (ts : List Interval) (s : State) : State := ts.foldr push s

@[simp] theorem put_nil (s : State) : put [] s = s := rfl
@[simp] theorem put_cons (i : Interval) (ts : List Interval) (s : State) :
    put (i::ts) s = push i (put ts s) := rfl
theorem put_append (xs ys : List Interval) (s : State) :
    put (xs ++ ys) s = put xs (put ys s) := by simp [put]
theorem put_emit (ts : List Interval) : put ts ⟨L,[]⟩ = emit ts := by
  induction ts <;> simp_all [emit]

/-- Each reader inverts its token sequence on any normal continuation.
    Backward uniqueness is required only for successful reads. -/
structure Exact {α : Type} (read : Reader α) (x : α) (ts : List Interval) : Prop where
  forward : ∀ t, Normal t → Normal (put ts t) ∧ read (put ts t) = some (x,t)
  backward : ∀ s t, Normal s → read s = some (x,t) → Normal t ∧ s = put ts t

theorem symbol_exact {M j : Nat} {row : List Nat} {i : Interval}
    (h : intervalAt M row j = some i) : Exact (readSymbol M row) j [i] where
  forward t ht := ⟨push_normal _ (interval_spec h).1 t ht,readSymbol_push h ht⟩
  backward s t hs hr := by
    obtain ⟨hn,k,hk,he⟩ := symbol_back hs hr
    rw [h] at hk
    cases hk
    exact ⟨hn,he⟩

end HBMR.Coding
