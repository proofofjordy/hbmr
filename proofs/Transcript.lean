import HBMR
namespace HBMR
open Bits

theorem value_bound (bs : List Bool) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [value, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem chop_bound (k n : Nat) (bs : List Bool) :
    ∀ i ∈ chop k n bs, i < 2^k := by
  induction n generalizing bs with
  | zero => simp [chop]
  | succ n ih =>
    rw [chop, List.forall_mem_cons]
    refine ⟨?_, ih _⟩
    apply Nat.lt_of_lt_of_le (value_bound _)
    apply Nat.pow_le_pow_right (by decide)
    simp <;> omega

private theorem restoreBits (n : Nat) (bs : List Bool) (h : n*8 ≤ bs.length) :
    bytesBits (readBytes n bs) = bs.take (n*8) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have ht : (bs.take 8).length = 8 := by rw [List.length_take]; omega
    have hb : readWord (bs.take 8) < 256 := by
      have := value_bound (bs.take 8).reverse
      rw [List.length_reverse, ht] at this
      exact this
    have hd : n*8 ≤ (bs.drop 8).length := by rw [List.length_drop]; omega
    change word 8 (readWord (bs.take 8) % 256) ++
      bytesBits (readBytes n (bs.drop 8)) = _
    rw [Nat.mod_eq_of_lt hb, word_read _ _ ht, ih _ hd, List.take_drop,
      Nat.succ_mul, Nat.add_comm (n*8)]
    have he := List.take_append_drop 8 (bs.take (8+n*8))
    rw [List.take_take, Nat.min_eq_left (by omega)] at he
    exact he

private theorem packedBits (bs : List Bool) :
    (bytesBits (readBytes ((bs.length+7)/8) (bs ++ List.replicate 7 false))).take
      bs.length = bs := by
  rw [restoreBits _ _ (by simp only [List.length_append, List.length_replicate]; omega),
    List.take_take, Nat.min_eq_left (by omega), List.take_left]

def Canonical (xs : Coeffs) := ∀ x ∈ xs, 0 ≤ x ∧ x < 12289

private theorem flat_inj (xs ys : Coeffs) (hx : Canonical xs) (hy : Canonical ys)
    (hl : xs.length = ys.length)
    (he : flatten 14 (xs.map fun x => (residue x).toNat) =
          flatten 14 (ys.map fun x => (residue x).toNat)) : xs = ys := by
  induction xs generalizing ys with
  | nil => symm; simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, flatten] at he
      obtain ⟨ha,hb⟩ := List.append_inj he (by rw [word_length,word_length])
      simp only [Canonical,List.forall_mem_cons] at hx hy
      have eq := congrArg readWord ha
      unfold residue at eq
      rw [read_word _ _ (by change _ < 16384; omega),
          read_word _ _ (by change _ < 16384; omega)] at eq
      rw [show x = y by omega, ih ys hx.2 hy.2 (by simpa using hl) hb]

theorem pack14_length (xs : Coeffs) : (pack14 xs).length = (xs.length*14+7)/8 := by
  simp only [pack14, readBytes, List.length_map, chop_length, flatten_length]

theorem pack14_injective {xs ys : Coeffs} (hx : Canonical xs) (hy : Canonical ys)
    (hl : xs.length = ys.length) (he : pack14 xs = pack14 ys) : xs = ys := by
  apply flat_inj xs ys hx hy hl
  let f := fun a : Coeffs => flatten 14 (a.map fun x => (residue x).toNat)
  have h : (f xs).length = (f ys).length := by simp [f,flatten_length,hl]
  calc
    f xs = (bytesBits (pack14 xs)).take (f xs).length := (packedBits _).symm
    _ = (bytesBits (pack14 ys)).take (f ys).length := by rw [he,h]
    _ = f ys := packedBits _

theorem key_injective (c d : Context) (hp : c.profile = d.profile)
    (h : pack14 c.h = pack14 d.h) : c.h = d.h :=
  pack14_injective c.keyRange d.keyRange (by rw [c.keySize,d.keySize,hp]) h

/-- Injectivity of the input formatting, without assuming hash injectivity. -/
theorem hash1_input_injective (p : Profile) {r s a b : Coeffs} {u v : Bytes}
    (hr : Canonical r) (hs : Canonical s) (ha : Canonical a) (hb : Canonical b)
    (hl : r.length = s.length) (hm : a.length = b.length)
    (h : domain 72 49 p ++ pack14 r ++ pack14 a ++ u =
         domain 72 49 p ++ pack14 s ++ pack14 b ++ v) :
    r = s ∧ a = b ∧ u = v := by
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h₁,h₂⟩ := List.append_inj h (by rw [pack14_length,pack14_length,hl])
  obtain ⟨h₃,h₄⟩ := List.append_inj h₂ (by rw [pack14_length,pack14_length,hm])
  exact ⟨pack14_injective hr hs hl h₁, pack14_injective ha hb hm h₃, h₄⟩
end HBMR
