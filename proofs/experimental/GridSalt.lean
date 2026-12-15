import Equation

/-!
Exploratory v5 salt packing only. The input is the original uniform vector
of gamma base-q digits. Its rank is written most significant bit first.
This module makes no change to the v4 target, verifier, or wire format.
-/
namespace HBMR.GridSalt
open Bits

def width : Profile → Nat
  | .f512 => 204
  | .f1024 => 327

set_option exponentiation.threshold 350 in
theorem width_minimal (p : Profile) :
    2^(width p - 1) < 12289^p.gam ∧ 12289^p.gam ≤ 2^width p := by
  cases p <;> decide

private def digits : Coeffs → Nat
  | [] => 0
  | x :: xs => 12289 * digits xs + x.toNat

private def expand : Nat → Nat → Coeffs
  | 0, _ => []
  | k+1, x => (x % 12289 : Nat) :: expand k (x / 12289)

def rank (rho : Coeffs) := digits rho.reverse
def unrank (p : Profile) (r : Nat) := (expand p.gam r).reverse

private theorem digits_spec (xs : Coeffs) (h : Canonical xs) :
    digits xs < 12289^xs.length ∧ expand xs.length (digits xs) = xs := by
  induction xs with
  | nil => exact ⟨by decide,rfl⟩
  | cons x xs ih =>
    rw [Canonical,List.forall_mem_cons] at h
    obtain ⟨hb,he⟩ := ih h.2
    rw [List.length_cons,Nat.pow_succ,digits,expand]
    refine ⟨by omega,?_⟩
    rw [show (12289 * digits xs + x.toNat) / 12289 = digits xs by omega,he]
    congr 1
    omega

def Salt (p : Profile) (rho : Coeffs) := rho.length = p.gam ∧ Canonical rho

theorem rank_spec {p : Profile} {rho : Coeffs} (h : Salt p rho) :
    rank rho < 12289^p.gam ∧ unrank p (rank rho) = rho := by
  have hd := digits_spec rho.reverse (by simpa only [Canonical,List.mem_reverse] using h.2)
  rw [List.length_reverse,h.1] at hd
  exact ⟨hd.1,by simp only [unrank,rank,hd.2,List.reverse_reverse]⟩

private theorem expand_spec (k r : Nat) (h : r < 12289^k) :
    (expand k r).length = k ∧ Canonical (expand k r) ∧ digits (expand k r) = r := by
  induction k generalizing r with
  | zero =>
    have hr : r = 0 := by simp at h; omega
    subst r
    exact ⟨rfl,by simp [Canonical,expand],rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨hl,hc,hd⟩ := ih (r/12289) (by omega)
    rw [expand,List.length_cons,hl,Canonical,List.forall_mem_cons,digits,hd]
    exact ⟨rfl,⟨⟨by omega,by omega⟩,hc⟩,by omega⟩

theorem unrank_spec (p : Profile) (r : Nat) (h : r < 12289^p.gam) :
    Salt p (unrank p r) ∧ rank (unrank p r) = r := by
  obtain ⟨hl,hc,hd⟩ := expand_spec _ _ h
  simp only [Salt,rank,unrank,List.length_reverse,List.reverse_reverse,hl,hd,Canonical,
    List.mem_reverse]
  exact ⟨⟨trivial,hc⟩,trivial⟩

def slots (p : Profile) := p.n - p.lam
def capacity (p : Profile) (m : Mode) := (slots p * m.bits - width p) / 8 - 2
def padding (p : Profile) (m : Mode) := (slots p * m.bits - width p) % 8

theorem budget (p : Profile) (m : Mode) :
    width p + ((capacity p m + 2)*8 + padding p m) = slots p * m.bits ∧
    capacity p m < 65536 := by
  cases p <;> cases m <;> decide

def pack (p : Profile) (m : Mode) (rho : Coeffs) (body : Bytes) :=
  chop m.bits (slots p) (word (width p) (rank rho) ++
    (bytesBits (buffer (capacity p m) body) ++ List.replicate (padding p m) false))

def decode (p : Profile) (m : Mode) (b : List Nat) (ov : Bytes) : Option (Coeffs × Bytes) := do
  let bs := flatten m.bits b
  let r := readWord (bs.take (width p))
  guard (r < 12289^p.gam)
  let rho := unrank p r
  let body := readPrefix (readBytes (capacity p m + 2) (bs.drop (width p))) ++ ov
  guard (body.length ≤ 65535 ∧ pack p m rho body = b ∧ body.drop (capacity p m) = ov)
  return (rho,body)

theorem roundtrip {p : Profile} {rho : Coeffs} (h : Salt p rho) (m : Mode)
    (body : Bytes) (hb : body.length ≤ 65535) :
    decode p m (pack p m rho body) (body.drop (capacity p m)) = some (rho,body) := by
  have ht : (word (width p) (rank rho) ++ (bytesBits (buffer (capacity p m) body) ++
      List.replicate (padding p m) false)).length = slots p * m.bits := by
    simp only [List.length_append,word_length,bytesBits,flatten_length,
      List.length_map,buffer_length,List.length_replicate]
    exact (budget p m).1
  have hu := bytes_roundtrip (buffer (capacity p m) body)
    (List.replicate (padding p m) false)
  rw [buffer_length] at hu
  obtain ⟨hr,he⟩ := rank_spec h
  have hw := Nat.lt_of_lt_of_le hr (width_minimal p).2
  unfold decode pack
  simp only [flatten_chop _ _ _ ht,List.take_left' (word_length _ _),
    List.drop_left' (word_length _ _),read_word _ _ hw,hu,
    prefix_roundtrip _ _ (budget p m).2,List.take_append_drop,he]
  simp [guard,hr,hb]

private theorem guarded {P : Prop} [Decidable P] {α : Type} {x : α}
    {k : Unit → Option α} (h : (guard P >>= k) = some x) : P ∧ k () = some x := by
  by_cases e : P
  · exact ⟨e,by simpa [guard,e] using h⟩
  · simp [guard,e,failure] at h

/-- Acceptance requires a canonical rank, prefix length, padding and overflow. -/
theorem decode_iff {p : Profile} {m : Mode} {b : List Nat} {ov : Bytes}
    {rho : Coeffs} {body : Bytes} :
    decode p m b ov = some (rho,body) ↔
      Salt p rho ∧ body.length ≤ 65535 ∧ pack p m rho body = b ∧
      body.drop (capacity p m) = ov := by
  constructor
  · intro h
    unfold decode at h
    dsimp only at h
    obtain ⟨ha,h⟩ := guarded h
    obtain ⟨hb,h⟩ := guarded h
    cases h
    exact ⟨(unrank_spec _ _ ha).1,hb⟩
  · rintro ⟨hs,hb,rfl,rfl⟩
    exact roundtrip hs m _ hb

def points (p : Profile) (m : Mode) (rho : Coeffs) (body : Bytes) :=
  (pack p m rho body).map (grid m)

theorem points_injective {p : Profile} {m : Mode} {rho sigma : Coeffs} {x y : Bytes}
    (hr : Salt p rho) (hs : Salt p sigma) (hx : x.length ≤ 65535) (hy : y.length ≤ 65535)
    (hm : points p m rho x = points p m sigma y)
    (ho : x.drop (capacity p m) = y.drop (capacity p m)) :
    rho = sigma ∧ x = y := by
  have h : pack p m rho x = pack p m sigma y := (List.map_inj_right (grid_injective m)).mp hm
  have hd := roundtrip hr m x hx
  rw [h,ho,roundtrip hs m y hy] at hd
  exact (Prod.mk.inj (Option.some.inj hd.symm))

theorem capacities :
    [Mode.m00, .m01, .m10, .m11].map (capacity .f512) = [95,157,219,280] ∧
    [Mode.m00, .m01, .m10, .m11].map (capacity .f1024) = [203,326,450,573] := by decide

/-- Fix the mask and the two parts of the tail equation. The resulting grid
    vector and overflow identify the original salt and body. -/
theorem recover_packed {p : Profile} {m : Mode} {rho : Coeffs} {body : Bytes}
    {d v tail : Coeffs} (hr : Salt p rho) (hb : body.length ≤ 65535)
    (hd : d.length = slots p)
    (he : unmask tail v = unmask d (points p m rho body)) :
    ∀ sigma y, Salt p sigma → y.length ≤ 65535 →
      unmask (observed v d) tail = points p m sigma y →
      body.drop (capacity p m) = y.drop (capacity p m) →
      rho = sigma ∧ body = y := by
  intro sigma y hs hy h ho
  have hlen : d.length = (points p m rho body).length := by
    simp [points,pack,chop_length,hd]
  have hc : Canonical (points p m rho body) := grid_canonical m _ _
  rw [recover_tail _ _ _ _ hc he hlen] at h
  exact points_injective hr hs hb hy h ho

end HBMR.GridSalt
