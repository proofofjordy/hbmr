import Init

/-!
# HBMR v4 — deterministic encoding and recovery

Target: Lean 4.37 core. No Mathlib or third-party libraries.
Section numbers refer to HBMR-v4.txt. This replaces the v3 record model.

* Byte = Fin 256. Lists are in wire order. Int represents coefficients.
* Context fixes the chain, public key, sender and profile. Oracle supplies F.
* The record model separates a decoded hint from its entropy representation.
* The byte verifier checks a proposed parse and compares the entire re-encoding.
  Its uniqueness theorem needs no law about the parser. Its completeness
  theorem requires the parser to invert the encoder on honest inputs.
* See "Proof boundary" at the end. No claim about probability or side channels.
-/

namespace HBMR

abbrev Byte := Fin 256
abbrev Bytes := List Byte
abbrev Coeffs := List Int

inductive Profile where
  | f512 | f1024
  deriving DecidableEq, Repr

inductive Mode where
  | m00 | m01 | m10 | m11
  deriving DecidableEq, Repr

namespace Profile

def tag : Profile → Nat | .f512 => 0 | .f1024 => 1
def n : Profile → Nat | .f512 => 512 | .f1024 => 1024
def lam : Profile → Nat | .f512 => 19 | .f1024 => 38
def gam : Profile → Nat | .f512 => 15 | .f1024 => 24
def t (p : Profile) := p.lam + p.gam
def d (p : Profile) := p.n - p.t
def limit : Profile → Nat | .f512 => 34034726 | .f1024 => 70265242
def bound : Profile → Nat | .f512 => 5833 | .f1024 => 8382
def streamMax : Profile → Nat | .f512 => 4236 | .f1024 => 8448

theorem dimensions (p : Profile) : p.t + p.d = p.n := by cases p <;> decide

theorem bound_spec (p : Profile) :
    p.bound * p.bound ≤ p.limit ∧ p.limit < (p.bound+1) * (p.bound+1) := by
  cases p <;> decide

theorem stream_formula (p : Profile) :
    p.streamMax = 4 + 2 * (3 * (p.n + p.t) + p.d + 2 * p.tag) := by
  cases p <;> decide

end Profile

namespace Mode
def tag : Mode → Nat | .m00 => 0 | .m01 => 1 | .m10 => 2 | .m11 => 3
def bits (m : Mode) := m.tag + 2
def levels (m : Mode) := 2 ^ m.bits
end Mode

def cap (p : Profile) (m : Mode) := p.d * m.bits / 8 - 2
def spare (p : Profile) (m : Mode) := p.d * m.bits % 8

theorem capacities :
    [Mode.m00, .m01, .m10, .m11].map (cap .f512) = [117,177,237,296] ∧
    [Mode.m00, .m01, .m10, .m11].map (cap .f1024) = [238,358,479,599] := by decide

theorem bit_budget (p : Profile) (m : Mode) :
    (cap p m + 2) * 8 + spare p m = p.d * m.bits := by
  cases p <;> cases m <;> decide

theorem cap_small (p : Profile) (m : Mode) : cap p m < 65536 := by
  cases p <;> cases m <;> decide

/-! ## 2. Big-endian fields, payload and message injectivity -/

def oct (x : Nat) : Byte := ⟨x % 256, Nat.mod_lt _ (by decide)⟩
def u2 (x : Nat) : Bytes := [oct (x / 256), oct x]
def u4 (x : Nat) : Bytes := u2 (x / 65536) ++ u2 x
def read2 (a b : Byte) := a.val * 256 + b.val

theorem read2_u2 (x : Nat) (h : x < 65536) :
    read2 (oct (x / 256)) (oct x) = x := by
  change (x / 256 % 256) * 256 + x % 256 = x
  omega

namespace Bits

/-- The recursive worker takes the low bit first. Reverse at field boundaries. -/
def little : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, v => decide (v % 2 = 1) :: little k (v / 2)

def value : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

theorem little_length (k v : Nat) : (little k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [little, ih]

theorem value_little (k v : Nat) (h : v < 2^k) : value (little k v) = v := by
  induction k generalizing v with
  | zero =>
    have hv : v = 0 := by change v < 1 at h; omega
    subst v
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hv : v / 2 < 2^k := by omega
    rw [little, value, ih _ hv]
    by_cases hb : v % 2 = 1
    · simp [hb] <;> omega
    · simp [hb] <;> omega

theorem little_value (bs : List Bool) : little bs.length (value bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hd : ((if b then 1 else 0) + 2 * value bs) / 2 = value bs := by
      cases b <;> simp <;> omega
    have hr : decide (((if b then 1 else 0) + 2 * value bs) % 2 = 1) = b := by
      cases b <;> simp <;> omega
    rw [List.length_cons, value, little, hd, hr, ih]

def word (k v : Nat) := (little k v).reverse
def readWord (bs : List Bool) := value bs.reverse

theorem word_length (k v : Nat) : (word k v).length = k := by
  simp [word, little_length]

theorem read_word (k v : Nat) (h : v < 2^k) : readWord (word k v) = v := by
  simpa [readWord, word] using value_little k v h

theorem word_read (k : Nat) (bs : List Bool) (h : bs.length = k) :
    word k (readWord bs) = bs := by
  have hh : bs.reverse.length = k := by simpa using h
  unfold word readWord
  rw [← hh, little_value, List.reverse_reverse]

def flatten (k : Nat) : List Nat → List Bool
  | [] => []
  | v :: vs => word k v ++ flatten k vs

def chop (k : Nat) : Nat → List Bool → List Nat
  | 0, _ => []
  | n+1, bs => readWord (bs.take k) :: chop k n (bs.drop k)

theorem chop_length (k n : Nat) (bs : List Bool) : (chop k n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [chop, ih]

theorem flatten_length (k : Nat) (vs : List Nat) :
    (flatten k vs).length = vs.length * k := by
  induction vs with
  | nil => simp [flatten]
  | cons v vs ih =>
    rw [flatten, List.length_append, word_length, ih, List.length_cons, Nat.succ_mul]
    omega

theorem flatten_chop (k n : Nat) (bs : List Bool) (h : bs.length = n*k) :
    flatten k (chop k n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    simp at h
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have ht : (bs.take k).length = k := by rw [List.length_take]; omega
    have hd : (bs.drop k).length = n*k := by rw [List.length_drop]; omega
    rw [chop, flatten, word_read k _ ht, ih _ hd, List.take_append_drop]

def bytesBits (bs : Bytes) := flatten 8 (bs.map Fin.val)
def readBytes (n : Nat) (bits : List Bool) := (chop 8 n bits).map oct

theorem bytes_roundtrip (bs : Bytes) (extra : List Bool) :
    readBytes bs.length (bytesBits bs ++ extra) = bs := by
  unfold readBytes bytesBits
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.val < 2^8 := b.isLt
    have hb' : oct b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    rw [List.length_cons, List.map_cons, flatten, List.append_assoc, chop,
        List.take_left' (word_length 8 b.val), List.drop_left' (word_length 8 b.val),
        read_word 8 _ hb, List.map_cons, hb', ih]

end Bits

def buffer (c : Nat) (body : Bytes) : Bytes :=
  let a := body.take c
  u2 a.length ++ a ++ List.replicate (c - a.length) (oct 0)

theorem buffer_length (c : Nat) (body : Bytes) : (buffer c body).length = c+2 := by
  simp [buffer, u2, List.length_take] <;> omega

def symbols (p : Profile) (m : Mode) (body : Bytes) : List Nat :=
  Bits.chop m.bits p.d
    (Bits.bytesBits (buffer (cap p m) body) ++ List.replicate (spare p m) false)

def readPrefix : Bytes → Bytes
  | hi :: lo :: rest => rest.take (read2 hi lo)
  | _ => []

def unpack (p : Profile) (m : Mode) (b : List Nat) (ov : Bytes) : Bytes :=
  readPrefix (Bits.readBytes (cap p m + 2) (Bits.flatten m.bits b)) ++ ov

theorem prefix_roundtrip (c : Nat) (body : Bytes) (hc : c < 65536) :
    readPrefix (buffer c body) = body.take c := by
  have hl : (body.take c).length < 65536 := by rw [List.length_take]; omega
  change ((body.take c) ++ List.replicate (c - (body.take c).length) (oct 0)).take
    (read2 (oct ((body.take c).length / 256)) (oct (body.take c).length)) = _
  rw [read2_u2 _ hl, List.take_left]

theorem payload_roundtrip (p : Profile) (m : Mode) (body : Bytes) :
    unpack p m (symbols p m body) (body.drop (cap p m)) = body := by
  have h : (Bits.bytesBits (buffer (cap p m) body) ++
      List.replicate (spare p m) false).length = p.d * m.bits := by
    simp only [Bits.bytesBits, List.length_append, Bits.flatten_length,
      List.length_map, buffer_length, List.length_replicate]
    exact bit_budget p m
  unfold unpack symbols
  rw [Bits.flatten_chop _ _ _ h]
  have hbytes := Bits.bytes_roundtrip (buffer (cap p m) body)
    (List.replicate (spare p m) false)
  rw [buffer_length] at hbytes
  rw [hbytes, prefix_roundtrip _ _ (cap_small p m), List.take_append_drop]

/-- The verifier accepts only fixed points of the complete split/repack operation. -/
/- Auxiliary payload-only decoder. The full verifier compares mkRecord instead. -/
def checkedUnpack (p : Profile) (m : Mode) (b : List Nat) (ov : Bytes) : Option Bytes :=
  let t := unpack p m b ov
  if t.length ≤ 65535 ∧ symbols p m t = b ∧ t.drop (cap p m) = ov then some t else none

theorem unpack_symbolsOf (p : Profile) (m : Mode) (t : Bytes) (ht : t.length ≤ 65535) :
    checkedUnpack p m (symbols p m t) (t.drop (cap p m)) = some t := by
  simp [checkedUnpack, payload_roundtrip, ht]

theorem symbolsOf_unpack (p : Profile) (m : Mode) (b : List Nat) (ov t : Bytes)
    (h : checkedUnpack p m b ov = some t) :
    t.length ≤ 65535 ∧ symbols p m t = b ∧ t.drop (cap p m) = ov := by
  unfold checkedUnpack at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    assumption
  · contradiction

def grid (m : Mode) (b : Nat) : Int := Int.ofNat (b * 12289 / m.levels)

theorem grid_injective (m : Mode) (i j : Nat) (h : grid m i = grid m j) : i = j := by
  have e : i * 12289 / m.levels = j * 12289 / m.levels := Int.ofNat.inj h
  cases m
  · change i * 12289 / 4 = j * 12289 / 4 at e; omega
  · change i * 12289 / 8 = j * 12289 / 8 at e; omega
  · change i * 12289 / 16 = j * 12289 / 16 at e; omega
  · change i * 12289 / 32 = j * 12289 / 32 at e; omega

def residue (x : Int) := x % 12289
def center (x : Int) := ((x + 6144) % 12289) - 6144

theorem center_range (x : Int) : -6144 ≤ center x ∧ center x ≤ 6144 := by
  unfold center
  omega

def pack14 (xs : Coeffs) : Bytes :=
  let bs := Bits.flatten 14 (xs.map fun x => (residue x).toNat)
  Bits.readBytes ((bs.length + 7) / 8) (bs ++ List.replicate 7 false)

/-- Fixed public context. The caller supplies an authenticated registration. -/
structure Context where
  profile : Profile
  chain : Bytes
  sender : Nat
  h : Coeffs
  chainSize : chain.length = 32
  senderRange : sender < 4294967296
  keySize : h.length = profile.n
  keyRange : ∀ x ∈ h, 0 ≤ x ∧ x < 12289

structure Message where
  mode : Mode
  body : Bytes
  deriving DecidableEq

def Message.ov (x : Message) (p : Profile) := x.body.drop (cap p x.mode)
def Message.b (x : Message) (p : Profile) := symbols p x.mode x.body

/-- ASCII tags HBMR4/M2, HBMR4/H1 and HBMR4/H2. -/
def domain (a b : Nat) (p : Profile) : Bytes :=
  [72,66,77,82,52,47,a,b,p.tag].map oct

def m2Base (c : Context) : Bytes :=
  domain 77 50 c.profile ++ c.chain ++ pack14 c.h ++ u4 c.sender

def msg2 (c : Context) (x : Message) : Bytes :=
  m2Base c ++ (oct x.mode.tag :: (u2 (x.ov c.profile).length ++ x.ov c.profile))

def msg1 (p : Profile) (x : Message) := (x.b p).map (grid x.mode)
def messageMap (c : Context) (x : Message) := (msg1 c.profile x, msg2 c x)

theorem mode_byte_injective (m m' : Mode) (h : oct m.tag = oct m'.tag) : m = m' := by
  revert h
  cases m <;> cases m' <;> decide

theorem msg2_injective (c : Context) (x y : Message) (h : msg2 c x = msg2 c y) :
    x.mode = y.mode ∧ x.ov c.profile = y.ov c.profile := by
  unfold msg2 at h
  have a := List.cons.inj (List.append_cancel_left h)
  refine ⟨mode_byte_injective _ _ a.1, ?_⟩
  have e := congrArg (fun bs : Bytes => bs.drop 2) a.2
  exact e

theorem message_map_injective (c : Context) (x y : Message)
    (h : messageMap c x = messageMap c y) : x = y := by
  have h1 : msg1 c.profile x = msg1 c.profile y := congrArg Prod.fst h
  have h2 : msg2 c x = msg2 c y := congrArg Prod.snd h
  obtain ⟨hm, ho⟩ := msg2_injective c x y h2
  unfold msg1 at h1
  rw [hm] at h1
  have hb : x.b c.profile = y.b c.profile :=
    (List.map_inj_right (grid_injective y.mode)).mp h1
  have hr : unpack c.profile x.mode (x.b c.profile) (x.ov c.profile) = x.body :=
    payload_roundtrip _ _ _
  rw [hm, hb, ho] at hr
  have hy : unpack c.profile y.mode (y.b c.profile) (y.ov c.profile) = y.body :=
    payload_roundtrip _ _ _
  have ht := hr.symm.trans hy
  cases x
  cases y
  cases hm
  cases ht
  rfl

/-! ## 3. Norm budget, exact lifts and hint choice -/

def cost (x : Int) := x.natAbs * x.natAbs
def normSq : Coeffs → Nat
  | [] => 0
  | x :: xs => cost x + normSq xs

theorem norm_append (xs ys : Coeffs) : normSq (xs ++ ys) = normSq xs + normSq ys := by
  induction xs with
  | nil => simp [normSq]
  | cons x xs ih => simp [normSq, ih, Nat.add_assoc]

theorem coeff_cost_le (xs : Coeffs) (x : Int) (hx : x ∈ xs) : cost x ≤ normSq xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [normSq]
    rcases List.mem_cons.mp hx with h | h
    · subst y; omega
    · have := ih h; omega

theorem coeff_le_of_normSq (p : Profile) (xs : Coeffs) (h : normSq xs ≤ p.limit)
    (x : Int) (hx : x ∈ xs) : x.natAbs ≤ p.bound := by
  have h1 := coeff_cost_le xs x hx
  unfold cost at h1
  have h2 := (Profile.bound_spec p).2
  by_cases hb : p.bound + 1 ≤ x.natAbs
  · have := Nat.mul_le_mul hb hb; omega
  · omega

def liftCount : Coeffs → Nat
  | [] => 0
  | x :: xs => (if 6144 < x.natAbs then 1 else 0) + liftCount xs

def liftIndex : Coeffs → Option Nat
  | [] => none
  | x :: xs =>
    if 6144 < x.natAbs then some 0 else (liftIndex xs).map Nat.succ

theorem lift_cost (xs : Coeffs) : 37761025 * liftCount xs ≤ normSq xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [liftCount, normSq]
    unfold cost
    split
    · rename_i h
      have h' : 6145 ≤ x.natAbs := h
      have hh := Nat.mul_le_mul h' h'
      change 37761025 ≤ x.natAbs * x.natAbs at hh
      omega
    · omega

theorem lift_unique (p : Profile) (xs : Coeffs) (h : normSq xs ≤ p.limit) :
    liftCount xs ≤ p.tag := by
  have hl := lift_cost xs
  cases p
  · change normSq xs ≤ 34034726 at h
    change liftCount xs ≤ 0
    omega
  · change normSq xs ≤ 70265242 at h
    change liftCount xs ≤ 1
    omega

theorem liftIndex_none (xs : Coeffs) (h : liftCount xs = 0) : liftIndex xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [liftCount] at h
    by_cases he : 6144 < x.natAbs
    · rw [ite_eq_left he] at h; omega
    · rw [ite_eq_right he] at h
      rw [liftIndex, ite_eq_right he, ih (by omega)]
      rfl

theorem no_lift_512 (xs : Coeffs) (h : normSq xs ≤ Profile.f512.limit) :
    liftIndex xs = none :=
  liftIndex_none xs (Nat.eq_zero_of_le_zero (lift_unique .f512 xs h))

theorem liftIndex_range (xs : Coeffs) (j : Nat) (h : liftIndex xs = some j) :
    j < xs.length := by
  induction xs generalizing j with
  | nil => simp [liftIndex] at h
  | cons x xs ih =>
    rw [liftIndex] at h
    rw [List.length_cons]
    split at h
    · have := Option.some.inj h; omega
    · cases he : liftIndex xs with
      | none => simp [he] at h
      | some i =>
        have hi := ih i he
        rw [he] at h
        have hj : i+1 = j := Option.some.inj h
        omega

def other (x : Int) := if x > 0 then x - 12289 else x + 12289

theorem center_small (x : Int) (h : x.natAbs ≤ 6144) : center x = x := by
  unfold center
  omega

/- Auxiliary scalar check for adapters recovering s1 in profile 0. -/
theorem center_recovers_512 (s point : Int) (h : s.natAbs ≤ 5833) :
    center (point - residue (point - s)) = s := by
  unfold residue center
  omega

theorem other_recovers (x : Int) (h : 6144 < x.natAbs) (hb : x.natAbs ≤ 8382) :
    other (center x) = x := by
  unfold other center
  split <;> omega

def restore : Option Nat → Coeffs → Coeffs
  | none, xs => xs
  | some _, [] => []
  | some 0, x :: xs => other x :: xs
  | some (j+1), x :: xs => x :: restore (some j) xs

theorem all_central (xs : Coeffs) (h : liftCount xs = 0) : xs.map center = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [liftCount] at h
    split at h
    · omega
    · rw [List.map_cons, center_small x (by omega), ih (by omega)]

theorem lift_recovers_1024 (xs : Coeffs) (h : normSq xs ≤ 70265242) :
    restore (liftIndex xs) (xs.map center) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hb : x.natAbs ≤ 8382 :=
      coeff_le_of_normSq .f1024 (x :: xs) h x (by simp)
    have hu : liftCount (x :: xs) ≤ 1 := lift_unique .f1024 _ h
    rw [liftCount] at hu
    rw [normSq] at h
    rw [List.map_cons, liftIndex]
    split
    · rename_i he
      rw [ite_eq_left he] at hu
      rw [restore, other_recovers x he hb, all_central xs (by omega)]
    · have hx := center_small x (by omega)
      have hr := ih (by omega)
      rw [hx]
      cases hi : liftIndex xs with
      | none =>
        rw [hi, restore] at hr
        change x :: xs.map center = _
        rw [hr]
      | some j =>
        rw [hi] at hr
        change x :: restore (some j) (xs.map center) = _
        rw [hr]

theorem lift_recovers (p : Profile) (xs : Coeffs) (h : normSq xs ≤ p.limit) :
    restore (liftIndex xs) (xs.map center) = xs := by
  apply lift_recovers_1024
  have hmax : p.limit ≤ 70265242 := by cases p <;> decide
  exact Nat.le_trans h hmax

/-- A norm statement only. This does not exhibit an actual signed record. -/
theorem two_lifts_possible :
    residue 6145 = residue (-6144) ∧ (6145 : Int) ≠ -6144 ∧
    cost 6145 ≤ Profile.f1024.limit ∧ cost (-6144) ≤ Profile.f1024.limit := by decide

theorem alternative_fits_iff (x : Int) (rest : Nat) (hc : x.natAbs ≤ 6144) :
    rest + cost (other x) ≤ Profile.f1024.limit ↔
      rest + (12289 - x.natAbs) * (12289 - x.natAbs) ≤ 70265242 := by
  have ha : (other x).natAbs = 12289 - x.natAbs := by
    unfold other
    split <;> omega
  unfold cost
  rw [ha]
  rfl

theorem alternative_min_magnitude (x : Int) (h : cost (other x) ≤ 70265242) :
    3907 ≤ x.natAbs := by
  have hb : (other x).natAbs ≤ 8382 :=
    coeff_le_of_normSq .f1024 [other x] (by simpa [normSq, Profile.limit] using h)
      _ (by simp)
  unfold other at hb
  split at hb <;> omega

/-- Scanning indices in ascending order and replacing only on strict improvement
    keeps the smaller symbol at an equal distance. -/
def best (score : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let j := best score i
    if score (i+1) < score j then i+1 else j

theorem best_spec (f : Nat → Nat) (n : Nat) :
    best f n ≤ n ∧ ∀ i, i ≤ n →
      f (best f n) ≤ f i ∧ (f (best f n) = f i → best f n ≤ i) := by
  induction n with
  | zero =>
    constructor
    · exact Nat.le_refl 0
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | succ n ih =>
    have hi := ih.1
    rw [best]
    dsimp only
    split
    · rename_i h
      refine ⟨Nat.le_refl _, ?_⟩
      intro i hai
      by_cases he : i = n+1
      · subst i; exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
      · have hh := (ih.2 i (by omega)).1
        constructor <;> omega
    · refine ⟨by omega, ?_⟩
      intro i hai
      by_cases he : i = n+1
      · subst i; constructor <;> omega
      · exact ih.2 i (by omega)

def guess (m : Mode) (u : Int) :=
  best (fun i => (center (grid m i - u)).natAbs) (m.levels - 1)

def makeHint (g b : List Nat) : Option (List Nat) := if b = g then none else some b

theorem hint_roundtrip (g b : List Nat) : (makeHint g b).getD g = b := by
  by_cases h : b = g <;> simp [makeHint, h]

theorem reject_redundant_hint (g : List Nat) : makeHint g g ≠ some g := by
  simp [makeHint]


/-! ## 3 and 5. Parsed records and the recovery equation

A signature uses a split integer s1. Length checks enforce the only allowed
split. The oracle stands for F(r,X) alone. The two distinct transcripts are
concrete, including the separate V() padding boundaries.
-/

structure Oracle where
  point : Nat → Bytes → Coeffs

def hash1 (o : Oracle) (p : Profile) (rho m1 : Coeffs) (m2 : Bytes) :=
  o.point p.lam (domain 72 49 p ++ pack14 rho ++ pack14 m1 ++ m2)

def hash2 (o : Oracle) (p : Profile) (c1 : Coeffs) :=
  o.point (p.n - p.lam) (domain 72 50 p ++ pack14 c1)

/-- Used to describe the sampler input. Oracle outputs must be canonical. -/
def target (o : Oracle) (c : Context) (x : Message) (rho : Coeffs) :=
  let p := c.profile
  let b := msg1 p x
  let y := hash1 o p rho b (msg2 c x)
  y ++ List.zipWith (fun d a => residue (d + a)) (hash2 o p y) (rho ++ b)

/-- Negacyclic product, one term per input coefficient for each output.
    Input lengths are checked at the record boundary. -/
def mul (n : Nat) (h s : Coeffs) : Coeffs :=
  let ha := h.toArray
  let sa := s.toArray
  (List.range n).map fun k =>
    residue ((List.range n).foldl (fun acc i =>
      let j := (k + n - i) % n
      let z := ha[i]?.getD 0 * sa[j]?.getD 0
      if i ≤ k then acc + z else acc - z) (0 : Int))

structure Front where
  pre : Coeffs
  s2 : Coeffs
  deriving DecidableEq

structure Signature where
  front : Front
  tail : Coeffs
  deriving DecidableEq

def Signature.energy (s : Signature) :=
  normSq s.front.pre + normSq s.tail + normSq s.front.s2

structure Witness where
  message : Message
  sig : Signature
  deriving DecidableEq

structure Record where
  mode : Mode
  ov : Bytes
  front : Front
  hint : Option (List Nat)
  liftAt : Option Nat
  deriving DecidableEq

structure View where
  c1 : Coeffs
  rho : Coeffs
  u : Coeffs

def view (o : Oracle) (c : Context) (f : Front) : View :=
  let p := c.profile
  let v := mul p.n c.h f.s2
  let w := List.zipWith (fun x y => residue (x+y)) f.pre v
  let c1 := w.take p.lam
  let mask := hash2 o p c1
  let sub := fun x y : Int => residue (x-y)
  ⟨c1, List.zipWith sub (w.drop p.lam) (mask.take p.gam),
    List.zipWith sub (v.drop p.t) (mask.drop p.gam)⟩

def observed (m1 tail : Coeffs) :=
  List.zipWith (fun a s => residue (a - s)) m1 tail

def unmask (u tail : Coeffs) :=
  List.zipWith (fun a s => residue (a + s)) u tail

def centeredTail (m1 u : Coeffs) :=
  List.zipWith (fun a z => center (a - z)) m1 u

theorem observed_unmask (u xs : Coeffs) (hl : u.length = xs.length) :
    observed (unmask u xs) xs = u.map residue := by
  induction u generalizing xs with
  | nil => cases xs <;> rfl
  | cons a u ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have h : u.length = xs.length := by simpa using hl
      have he : residue (residue (a+x) - x) = residue a := by unfold residue; omega
      change residue (residue (a+x) - x) :: observed (unmask u xs) xs =
        residue a :: u.map residue
      rw [he, ih xs h]

theorem centered_unmask (u xs : Coeffs) (hl : u.length = xs.length) :
    centeredTail (unmask u xs) u = xs.map center := by
  induction u generalizing xs with
  | nil => cases xs <;> simp_all [centeredTail, unmask]
  | cons a u ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have h : u.length = xs.length := by simpa using hl
      have he : center (residue (a+x) - a) = center x := by
        unfold residue center
        omega
      change center (residue (a+x) - a) :: centeredTail (unmask u xs) u =
        center x :: xs.map center
      rw [he, ih xs h]

/-- Falcon-MRM validity in verifier (extraction) form. The first two vector
    slices are c1 and rho. The last is unmask u tail. Includes the HBMR body length bound. -/
def MRMValid (o : Oracle) (c : Context) (w : Witness) : Prop :=
  let p := c.profile
  let v := view o c w.sig.front
  w.message.body.length ≤ 65535 ∧
  w.sig.front.pre.length = p.t ∧ w.sig.front.s2.length = p.n ∧
  w.sig.tail.length = p.d ∧ w.sig.energy ≤ p.limit ∧
  v.c1.length = p.lam ∧ v.rho.length = p.gam ∧ v.u.length = p.d ∧
  unmask v.u w.sig.tail = msg1 p w.message ∧
  hash1 o p v.rho (msg1 p w.message) (msg2 c w.message) = v.c1

instance validDec (o : Oracle) (c : Context) (w : Witness) : Decidable (MRMValid o c w) := by
  unfold MRMValid
  infer_instance

theorem valid_energy {o : Oracle} {c : Context} {w : Witness}
    (h : MRMValid o c w) : w.sig.energy ≤ c.profile.limit := h.2.2.2.2.1

theorem valid_tail {o : Oracle} {c : Context} {w : Witness}
    (h : MRMValid o c w) : normSq w.sig.tail ≤ c.profile.limit := by
  have he := valid_energy h
  unfold Signature.energy at he
  omega

theorem valid_parts {o : Oracle} {c : Context} {w : Witness} (h : MRMValid o c w) :
    (view o c w.sig.front).u.length = w.sig.tail.length ∧
    (view o c w.sig.front).u.map residue = (view o c w.sig.front).u ∧
    unmask (view o c w.sig.front).u w.sig.tail = msg1 c.profile w.message ∧
    hash1 o c.profile (view o c w.sig.front).rho
      (msg1 c.profile w.message) (msg2 c w.message) = (view o c w.sig.front).c1 := by
  obtain ⟨_, _, _, ht, _, _, _, hu, hm, hh⟩ := h
  have hr : (view o c w.sig.front).u.map residue = (view o c w.sig.front).u := by
    simp only [view, List.map_zipWith]
    have idm : (fun x y : Int => residue (residue (x-y))) = (fun x y => residue (x-y)) := by
      funext x y
      unfold residue
      omega
    rw [idm]
  exact ⟨hu.trans ht.symm, hr, hm, hh⟩

theorem observations_agree {o : Oracle} {c : Context} {w : Witness}
    (h : MRMValid o c w) :
    observed (msg1 c.profile w.message) w.sig.tail = (view o c w.sig.front).u := by
  obtain ⟨hl, hr, hm, _⟩ := valid_parts h
  rw [← hm, observed_unmask _ _ hl, hr]

/-- Deterministic recoding of one accepted integer pair. No hash queries. -/
def mkRecord (p : Profile) (w : Witness) : Record :=
  let x := w.message
  let u := observed (msg1 p x) w.sig.tail
  ⟨x.mode, x.ov p, w.sig.front, makeHint (u.map (guess x.mode)) (x.b p),
   liftIndex w.sig.tail⟩

/-- Candidate reconstruction only. No caller should release it before verification. -/
def recover (o : Oracle) (c : Context) (r : Record) : Witness :=
  let u := (view o c r.front).u
  let b := r.hint.getD (u.map (guess r.mode))
  let xs := centeredTail (b.map (grid r.mode)) u
  ⟨⟨r.mode, unpack c.profile r.mode b r.ov⟩, ⟨r.front, restore r.liftAt xs⟩⟩

theorem recover_mkRecord (o : Oracle) (c : Context) (w : Witness)
    (hv : MRMValid o c w) : recover o c (mkRecord c.profile w) = w := by
  obtain ⟨hl, _, hm, _⟩ := valid_parts hv
  have hc : centeredTail (msg1 c.profile w.message) (view o c w.sig.front).u =
      w.sig.tail.map center := by
    rw [← hm, centered_unmask _ _ hl]
  have hp : unpack c.profile w.message.mode (w.message.b c.profile)
      (w.message.ov c.profile) = w.message.body := payload_roundtrip _ _ _
  unfold msg1 at hc
  simp only [recover, mkRecord, observations_agree hv, hint_roundtrip, hp, hc,
    lift_recovers c.profile _ (valid_tail hv)]
  <;> rfl

/-- Exact re-creation checks the entire parsed representation. In particular,
    nonmaximal overflow, nonzero spare bits, redundant hints, and bad lift
    flags/indices cannot survive equality with the reconstructed record. -/
def verify (o : Oracle) (c : Context) (r : Record) : Option Witness :=
  if MRMValid o c (recover o c r) ∧ mkRecord c.profile (recover o c r) = r then
    some (recover o c r)
  else none

theorem verify_mkRecord (o : Oracle) (c : Context) (w : Witness)
    (hv : MRMValid o c w) : verify o c (mkRecord c.profile w) = some w := by
  unfold verify
  rw [recover_mkRecord o c w hv, ite_eq_left ⟨hv, rfl⟩]

theorem verify_canonical {o : Oracle} {c : Context} {r : Record} {w : Witness}
    (h : verify o c r = some w) : MRMValid o c w ∧ mkRecord c.profile w = r := by
  unfold verify at h
  split at h
  · rename_i hh
    rw [← Option.some.inj h]
    exact hh
  · contradiction

theorem verify_sound {o : Oracle} {c : Context} {r : Record} {w : Witness}
    (h : verify o c r = some w) : MRMValid o c w := (verify_canonical h).1

/-- This is the base scheme's full signature, with the fixed split of s1. -/
def tuple (c : Context) (w : Witness) := (msg2 c w.message, w.sig)

theorem tuple_injective {o : Oracle} {c : Context} {w z : Witness}
    (hw : MRMValid o c w) (hz : MRMValid o c z)
    (ht : tuple c w = tuple c z) : w = z := by
  have hs : w.sig = z.sig := congrArg Prod.snd ht
  have h2 : msg2 c w.message = msg2 c z.message := congrArg Prod.fst ht
  have h1 : msg1 c.profile w.message = msg1 c.profile z.message := by
    rw [← (valid_parts hw).2.2.1, ← (valid_parts hz).2.2.1, hs]
  have hm := message_map_injective c w.message z.message
    (show messageMap c w.message = messageMap c z.message from by
      unfold messageMap
      rw [h1, h2])
  cases w
  cases z
  cases hs
  cases hm
  rfl

theorem verify_inj {o : Oracle} {c : Context} {r s : Record} {w z : Witness}
    (hr : verify o c r = some w) (hs : verify o c s = some z)
    (ht : tuple c w = tuple c z) : r = s := by
  have he := tuple_injective (verify_sound hr) (verify_sound hs) ht
  subst z
  exact (verify_canonical hr).2.symm.trans (verify_canonical hs).2


/-! ## 4.1. Frequency tables and escape rules

The allocation is executable. Its checked constructor certifies a returned
row. Total success of the allocator on all contexts is a separate obligation.
-/
namespace Coding

def scale : Nat := 2^96

def seed : Profile → Nat
  | .f512 => 79226720370040487022433944886
  | .f1024 => 79226765436650140132995742622

def weightsAux (z : Nat) : Nat → Nat → Nat → List Nat
  | 0, w, _ => [w]
  | k+1, w, r => w :: weightsAux z k (w*r / scale) (r*z / scale)

private def buildWeights (p : Profile) : List Nat :=
  weightsAux (seed p * seed p / scale) 6144 scale (seed p)

private def weights512 := (buildWeights .f512).toArray
private def weights1024 := (buildWeights .f1024).toArray

def weights : Profile → Array Nat
  | .f512 => weights512
  | .f1024 => weights1024

/-- Remove below-one indices simultaneously. Each nonterminal call removes
    at least one active index. Membership and rank are over original indices. -/
def allocate (ws : List Nat) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel+1, active, r =>
    let w := fun i => ws.getD i 0
    let z := (active.map w).sum
    let low := active.filter fun i => decide (r * w i < z)
    if low = [] then
      let base := fun i => r * w i / z
      let remn := fun i => r * w i % z
      let extra := r - (active.map base).sum
      let rank := active.mergeSort fun i j =>
        decide (remn i > remn j ∨ (remn i = remn j ∧ i ≤ j))
      let winners := rank.take extra
      (List.range ws.length).map fun i =>
        if i ∈ active then base i + (if i ∈ winners then 1 else 0) else 1
    else
      allocate ws fuel (active.filter fun i => decide (i ∉ low)) (r - low.length)

def checkedRow (total count : Nat) (fs : List Nat) : Option (List Nat) :=
  if fs.sum = total ∧ fs.length = count ∧ 0 ∉ fs then some fs else none

theorem cdf_valid {total count : Nat} {fs row : List Nat}
    (h : checkedRow total count fs = some row) :
    row.sum = total ∧ row.length = count ∧ ∀ f ∈ row, 0 < f := by
  unfold checkedRow at h
  split at h
  · rename_i hv
    have he := Option.some.inj h
    subst row
    refine ⟨hv.1, hv.2.1, ?_⟩
    intro f hf
    have hn : f ≠ 0 := by
      intro hz
      subst f
      exact hv.2.2 hf
    omega
  · contradiction

def rowFor (total : Nat) (ws : List Nat) :=
  checkedRow total ws.length (allocate ws (ws.length+1) (List.range ws.length) total)

private def buildCoeffRow (p : Profile) :=
  let w := weights p
  rowFor 65536 (((List.range 2049).map fun (i : Nat) =>
    w[((i : Int) - 1024).natAbs]?.getD 0) ++ [0])

private def coeff512 := buildCoeffRow .f512
private def coeff1024 := buildCoeffRow .f1024

def coeffRow : Profile → Option (List Nat)
  | .f512 => coeff512
  | .f1024 => coeff1024

def hintRow (p : Profile) (m : Mode) (u : Int) :=
  let w := weights p
  rowFor 4096 ((List.range m.levels).map fun i =>
    w[(center (grid m i - u)).natAbs]?.getD 0)

inductive Code where
  | direct (i : Nat)
  | escape (hi lo : Byte)
  deriving DecidableEq

def coeffCode (p : Profile) (x : Int) : Code :=
  if x.natAbs ≤ 1024 then .direct (x+1024).toNat
  else
    let u := (x + (p.bound : Int)).toNat
    .escape (oct (u / 256)) (oct u)

def readCoeff (p : Profile) : Code → Option Int
  | .direct i => if i ≤ 2048 then some ((i : Int) - 1024) else none
  | .escape hi lo =>
    let x := (read2 hi lo : Int) - (p.bound : Int)
    if 1024 < x.natAbs ∧ x.natAbs ≤ p.bound then some x else none

theorem coeff_roundtrip (p : Profile) (x : Int) (hx : x.natAbs ≤ p.bound) :
    readCoeff p (coeffCode p x) = some x := by
  have hmax : p.bound ≤ 8382 := by cases p <;> decide
  by_cases h : x.natAbs ≤ 1024
  · have hi : (x+1024).toNat ≤ 2048 := by omega
    have he : ((x+1024).toNat : Int) - 1024 = x := by omega
    simp only [coeffCode, ite_eq_left h, readCoeff, ite_eq_left hi, he]
  · have hi : (x + (p.bound : Int)).toNat < 65536 := by omega
    have he : ((x + (p.bound : Int)).toNat : Int) - (p.bound : Int) = x := by omega
    have hp : 1024 < x.natAbs := by omega
    simp only [coeffCode, ite_eq_right h, readCoeff, read2_u2 _ hi, he, ite_eq_left (And.intro hp hx)]

theorem escape_unique (p : Profile) (a : Code) (x : Int) (h : readCoeff p a = some x) :
    coeffCode p x = a := by
  cases a with
  | direct i =>
    rw [readCoeff] at h
    split at h
    · have e := Option.some.inj h
      have hx : x.natAbs ≤ 1024 := by omega
      have hi : (x+1024).toNat = i := by omega
      simp [coeffCode, hx, hi]
    · contradiction
  | escape hi lo =>
    simp only [readCoeff] at h
    split at h
    · rename_i hv
      have e := Option.some.inj h
      have hn : ¬ x.natAbs ≤ 1024 := by rw [← e]; omega
      have he : (x + (p.bound : Int)).toNat = read2 hi lo := by omega
      have hh : oct (read2 hi lo / 256) = hi := by
        apply Fin.ext
        change (hi.val * 256 + lo.val) / 256 % 256 = hi.val
        omega
      have hl : oct (read2 hi lo) = lo := by
        apply Fin.ext
        change (hi.val * 256 + lo.val) % 256 = lo.val
        omega
      simp only [coeffCode, ite_eq_right hn, he, hh, hl]
    · contradiction

/-! ## 4.2. Byte rANS for a known interval -/

abbrev L : Nat := 8388608

structure Interval where
  total : Nat
  start : Nat
  freq : Nat
  deriving DecidableEq

def Allowed (i : Interval) : Prop :=
  (i.total = 256 ∨ i.total = 4096 ∨ i.total = 65536) ∧
  0 < i.freq ∧ i.start + i.freq ≤ i.total

instance allowedDec (i : Interval) : Decidable (Allowed i) := by
  unfold Allowed
  infer_instance

def update (i : Interval) (x : Nat) : Nat :=
  i.total * (x / i.freq) + (x % i.freq + i.start)

def undo (i : Interval) (y : Nat) : Nat :=
  i.freq * (y / i.total) + y % i.total - i.start

theorem slot_correct (i : Interval) (hi : Allowed i) (x : Nat) :
    update i x % i.total = x % i.freq + i.start ∧
    update i x / i.total = x / i.freq := by
  have hr := Nat.mod_lt x hi.2.1
  have hb := hi.2.2
  have hm : 0 < i.total := by omega
  have ht : x % i.freq + i.start < i.total := by omega
  unfold update
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hm,
      Nat.div_eq_of_lt ht, Nat.add_zero]
  exact ⟨rfl, rfl⟩

theorem rans_step_inverse (i : Interval) (hi : Allowed i) (x : Nat) :
    undo i (update i x) = x := by
  obtain ⟨hr, hd⟩ := slot_correct i hi x
  unfold undo
  rw [hd, hr, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.div_add_mod]

def cut (i : Interval) := L / i.total * i.freq

theorem cut_bounds (i : Interval) (h : Allowed i) : 128 ≤ cut i ∧ cut i ≤ L := by
  have hf := h.2.1
  have hu := h.2.2
  unfold cut L
  rcases h.1 with e | e | e <;> rw [e] <;> omega

structure State where
  x : Nat
  bytes : Bytes
  deriving DecidableEq

def Normal (s : State) := L ≤ s.x ∧ s.x < 256 * L

def spill (s : State) : State := ⟨s.x / 256, oct s.x :: s.bytes⟩
def pull (s : State) : State :=
  match s.bytes with
  | [] => s  -- a short state with no bytes is rejected by the reader
  | b :: bs => ⟨256 * s.x + b.val, bs⟩

theorem pull_spill (s : State) : pull (spill s) = s := by
  cases s with
  | mk x bs =>
    change State.mk (256 * (x/256) + x%256) bs = State.mk x bs
    rw [Nat.div_add_mod]

def reduceState (t : Nat) (s : State) : State :=
  if s.x < 256*t then s
  else if (spill s).x < 256*t then spill s else spill (spill s)

def refill (s : State) : State :=
  if L ≤ s.x then s else if L ≤ (pull s).x then pull s else pull (pull s)

theorem reduce_bounds (t : Nat) (ht : 128 ≤ t ∧ t ≤ L)
    (s : State) (hs : Normal s) :
    t ≤ (reduceState t s).x ∧ (reduceState t s).x < 256*t := by
  unfold Normal L at hs
  unfold L at ht
  unfold reduceState
  split
  · constructor <;> omega
  · by_cases hh : (spill s).x < 256*t
    · rw [ite_eq_left hh]
      change t ≤ s.x / 256 ∧ s.x / 256 < 256*t
      exact ⟨by omega, hh⟩
    · rw [ite_eq_right hh]
      change ¬ s.x / 256 < 256*t at hh
      change t ≤ s.x / 256 / 256 ∧ s.x / 256 / 256 < 256*t
      constructor <;> omega

theorem refill_reduce (s : State) (hs : Normal s) (t : Nat) :
    refill (reduceState t s) = s := by
  have h1 : ¬ L ≤ (spill s).x := by
    change ¬ L ≤ s.x / 256
    unfold Normal L at hs
    unfold L
    omega
  have h2 : ¬ L ≤ (spill (spill s)).x := by
    change ¬ L ≤ s.x / 256 / 256
    unfold Normal L at hs
    unfold L
    omega
  unfold reduceState
  split
  · simp only [refill, ite_eq_left hs.1]
  · split
    · simp only [refill, ite_eq_right h1, pull_spill, ite_eq_left hs.1]
    · simp only [refill, ite_eq_right h2, pull_spill, ite_eq_right h1]

def push (i : Interval) (s : State) : State :=
  let y := reduceState (cut i) s
  ⟨update i y.x, y.bytes⟩

def pop (i : Interval) (s : State) : State := refill ⟨undo i s.x, s.bytes⟩

theorem pop_push (i : Interval) (hi : Allowed i) (s : State) (hs : Normal s) :
    pop i (push i s) = s := by
  simp only [push, pop, rans_step_inverse i hi]
  exact refill_reduce s hs _

theorem push_normal (i : Interval) (hi : Allowed i) (s : State) (hs : Normal s) :
    Normal (push i s) := by
  let x := (reduceState (cut i) s).x
  have hx : cut i ≤ x ∧ x < 256 * cut i := reduce_bounds _ (cut_bounds i hi) s hs
  have hlo : L / i.total ≤ x / i.freq := (Nat.le_div_iff_mul_le hi.2.1).2 hx.1
  have hhi : x / i.freq < 256 * (L / i.total) := by
    apply (Nat.div_lt_iff_lt_mul hi.2.1).2
    rw [Nat.mul_assoc]
    exact hx.2
  have hd := (slot_correct i hi x).2
  have hl : L / i.total ≤ update i x / i.total := hd.symm ▸ hlo
  have hu : update i x / i.total < 256 * (L / i.total) := hd.symm ▸ hhi
  change L ≤ update i x ∧ update i x < 256 * L
  have hm : 0 < i.total := Nat.lt_of_lt_of_le hi.2.1
    (Nat.le_trans (Nat.le_add_left _ _) hi.2.2)
  have hl' := (Nat.le_div_iff_mul_le hm).1 hl
  have hu' := (Nat.div_lt_iff_lt_mul hm).1 hu
  have hdiv : L / i.total * i.total = L := by
    rcases hi.1 with e | e | e <;> rw [e] <;> decide
  rw [hdiv] at hl'
  rw [Nat.mul_assoc, hdiv] at hu'
  exact ⟨hl', hu'⟩

def emit : List Interval → State
  | [] => ⟨L, []⟩
  | i :: is => push i (emit is)

def consumeKnown : List Interval → State → State
  | [], s => s
  | i :: is, s => consumeKnown is (pop i s)

theorem emit_normal (is : List Interval) (h : ∀ i ∈ is, Allowed i) : Normal (emit is) := by
  induction is with
  | nil => exact ⟨Nat.le_refl _, by decide⟩
  | cons i is ih =>
    exact push_normal i (h i (by simp)) _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- Arithmetic inversion given the actual interval trace. This is distinct from
    a context-driven byte parser finding that trace. -/
theorem rans_roundtrip (is : List Interval) (h : ∀ i ∈ is, Allowed i) :
    consumeKnown is (emit is) = ⟨L, []⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have ht : ∀ j ∈ is, Allowed j := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [emit, consumeKnown, pop_push _ (h i (by simp)) _ (emit_normal is ht)]
    exact ih ht

theorem emitted_size (is : List Interval) : (emit is).bytes.length ≤ 2 * is.length := by
  induction is with
  | nil => decide
  | cons i is ih =>
    rw [emit, List.length_cons]
    change (reduceState (cut i) (emit is)).bytes.length ≤ _
    unfold reduceState
    split
    · omega
    · split <;> simp only [spill, List.length_cons] <;> omega

theorem stream_size_bound (p : Profile) (is : List Interval)
    (h : is.length ≤ 3 * (p.n + p.t) + p.d + 2 * p.tag) :
    4 + (emit is).bytes.length ≤ p.streamMax := by
  rw [Profile.stream_formula]
  have := emitted_size is
  omega


/-! ## 4. Forward symbols and wire encoder -/

def byteInterval (b : Byte) : Interval := ⟨256, b.val, 1⟩

def intervalAt (total : Nat) (row : List Nat) (i : Nat) : Option Interval :=
  let a : Interval := ⟨total, (row.take i).sum, row.getD i 0⟩
  if Allowed a then some a else none

def coeffTokens (p : Profile) (row : List Nat) (x : Int) : Option (List Interval) := do
  guard (x.natAbs ≤ p.bound)
  match coeffCode p x with
  | .direct i => return [← intervalAt 65536 row i]
  | .escape a b => return [← intervalAt 65536 row 2049, byteInterval a, byteInterval b]

def hintTokens (p : Profile) (m : Mode) (u : Coeffs) (b : List Nat) :
    Option (List Interval) := do
  guard (u.length = b.length)
  (u.zip b).mapM fun (v,i) => do
    let row ← hintRow p m v
    intervalAt 4096 row i

def tokens (p : Profile) (w : Witness) : Option (List Interval) := do
  let r := mkRecord p w
  let row ← coeffRow p
  let cs ← (r.front.s2 ++ r.front.pre).mapM (coeffTokens p row)
  let hs ← match r.hint with
    | none => some []
    | some b => hintTokens p r.mode (observed (msg1 p w.message) w.sig.tail) b
  let ls := match r.liftAt with
    | none => []
    | some j => (u2 j).map byteInterval
  return cs.flatten ++ hs ++ ls

def control (p : Profile) (r : Record) : Byte :=
  oct ((if r.liftAt.isSome then 16 else 0) + 8*p.tag + 2*r.mode.tag +
    (if r.hint.isSome then 1 else 0))

def magic : Bytes := [72,66,77,52].map oct

def encodeRecord (c : Context) (w : Witness) : Option Bytes := do
  let p := c.profile
  guard (w.message.body.length ≤ 65535 ∧ w.sig.energy ≤ p.limit)
  guard (w.sig.front.s2.length = p.n ∧ w.sig.front.pre.length = p.t ∧
    w.sig.tail.length = p.d)
  let r := mkRecord p w
  let trace ← tokens p w
  let s := emit trace
  guard (4 + s.bytes.length ≤ p.streamMax)
  return magic ++ u4 c.sender ++ [control p r] ++ u2 r.ov.length ++ r.ov ++
    u4 s.x ++ s.bytes

/-! ## 5. Raw parser. No inverse property is assumed by the uniqueness proof. -/

def read4 (a b c d : Byte) := read2 a b * 65536 + read2 c d

def findSlot (slot : Nat) : List Nat → Option Nat
  | [] => none
  | f :: fs => if slot < f then some 0 else (findSlot (slot-f) fs).map Nat.succ

def readSymbol (total : Nat) (row : List Nat) (s : State) : Option (Nat × State) := do
  let j ← findSlot (s.x % total) row
  let i ← intervalAt total row j
  let next := pop i s
  guard (L ≤ next.x ∧ next.x < 256*L)
  return (j, next)

def readUniform (s : State) : Option (Byte × State) := do
  let b := oct s.x
  let next := pop (byteInterval b) s
  guard (L ≤ next.x ∧ next.x < 256*L)
  return (b, next)

theorem findSlot_correct (row : List Nat) (j v : Nat)
    (lo : (row.take j).sum ≤ v)
    (hi : v < (row.take j).sum + row.getD j 0) :
    findSlot v row = some j := by
  induction row generalizing j v with
  | nil => simp [List.getD] at hi
  | cons f fs ih =>
    cases j with
    | zero =>
      have hv : v < f := by simpa [List.getD] using hi
      rw [findSlot, ite_eq_left hv]
    | succ j =>
      have h1 : f + (fs.take j).sum ≤ v := by simpa using lo
      have h2 : v < f + (fs.take j).sum + fs.getD j 0 := by
        simpa [List.getD] using hi
      rw [findSlot, ite_eq_right (by omega : ¬ v < f)]
      rw [ih j (v-f) (by omega) (by omega)]
      rfl

theorem interval_spec {M j : Nat} {row : List Nat} {i : Interval}
    (h : intervalAt M row j = some i) :
    Allowed i ∧ i.total = M ∧ i.start = (row.take j).sum ∧ i.freq = row.getD j 0 := by
  simp only [intervalAt] at h
  split at h
  · rename_i hv
    rw [← Option.some.inj h]
    exact ⟨hv,rfl,rfl,rfl⟩
  · contradiction

/-- The decoder identifies the correct symbol from the slot alone. -/
theorem readSymbol_push {M j : Nat} {row : List Nat} {i : Interval} {s : State}
    (h : intervalAt M row j = some i) (hs : Normal s) :
    readSymbol M row (push i s) = some (j,s) := by
  obtain ⟨hv, hm, hp, hf⟩ := interval_spec h
  have hx : (push i s).x % M =
      (reduceState (cut i) s).x % i.freq + i.start := by
    rw [← hm]
    exact (slot_correct i hv _).1
  have hr := Nat.mod_lt (reduceState (cut i) s).x hv.2.1
  have found : findSlot ((push i s).x % M) row = some j :=
    findSlot_correct row j _ (by omega) (by omega)
  simp [readSymbol, found, h, pop_push i hv s hs, guard, hs.1, hs.2]

theorem readUniform_push (b : Byte) (s : State) (hs : Normal s) :
    readUniform (push (byteInterval b) s) = some (b,s) := by
  have hi : Allowed (byteInterval b) := by
    have := b.isLt
    simp [Allowed, byteInterval] <;> omega
  have hx : oct (push (byteInterval b) s).x = b := by
    apply Fin.ext
    have hh := (slot_correct _ hi (reduceState (cut (byteInterval b)) s).x).1
    simpa only [oct, push, byteInterval, Nat.mod_one, Nat.zero_add] using hh
  simp [readUniform, hx, pop_push _ hi _ hs, guard, hs.1, hs.2]


def readOne (p : Profile) (row : List Nat) (s : State) : Option (Int × State) := do
  let (i, t) ← readSymbol 65536 row s
  if i = 2049 then
    let (a, v) ← readUniform t
    let (b, z) ← readUniform v
    return (← readCoeff p (.escape a b), z)
  else
    return (← readCoeff p (.direct i), t)

def readMany {α : Type} (one : State → Option (α × State)) :
    Nat → State → Option (List α × State)
  | 0, s => some ([], s)
  | k+1, s => do
    let (a, t) ← one s
    let (as', z) ← readMany one k t
    return (a :: as', z)

def readHint (p : Profile) (m : Mode) : Coeffs → State → Option (List Nat × State)
  | [], s => some ([], s)
  | v :: vs, s => do
    let row ← hintRow p m v
    let (i, t) ← readSymbol 4096 row s
    let (js, z) ← readHint p m vs t
    return (i :: js, z)

def modeOf : Nat → Mode
  | 0 => .m00 | 1 => .m01 | 2 => .m10 | _ => .m11

def parseStream (o : Oracle) (c : Context) (ctrl : Byte) (ov stream : Bytes) :
    Option Record := do
  let p := c.profile
  let m := modeOf (ctrl.val / 2 % 4)
  guard (ctrl.val < 32 ∧ ctrl.val / 8 % 2 = p.tag ∧ ctrl.val / 16 ≤ p.tag)
  guard (ov.length ≤ 65535 - cap p m ∧ stream.length ≤ p.streamMax)
  let a :: b :: d :: e :: stack := stream | none
  let x := read4 a b d e
  guard (L ≤ x ∧ x < 256*L)
  let row ← coeffRow p
  let (s2, t) ← readMany (readOne p row) p.n ⟨x,stack⟩
  let (pre, s) ← readMany (readOne p row) p.t t
  guard (normSq pre + normSq s2 ≤ p.limit)
  let f : Front := ⟨pre,s2⟩
  let (hint, v) ← if ctrl.val % 2 = 1 then do
      let u := (view o c f).u
      guard (u.length = p.d)
      let (js, v) ← readHint p m u s
      pure (some js, v)
    else pure (none, s)
  let (idx, z) ← if 16 ≤ ctrl.val then do
      let (hi, y) ← readUniform v
      let (lo, z) ← readUniform y
      let j := read2 hi lo
      guard (j < p.d)
      pure (some j, z)
    else pure (none, v)
  guard (z.x = L ∧ z.bytes = [])
  return ⟨m,ov,f,hint,idx⟩

def parse (o : Oracle) (c : Context) (bs : Bytes) : Option Record := do
  guard (bs.take 8 = magic ++ u4 c.sender)
  let ctrl :: hi :: lo :: rest := bs.drop 8 | none
  let size := read2 hi lo
  guard (size ≤ rest.length)
  parseStream o c ctrl (rest.take size) (rest.drop size)

end Coding

/-! ## 5–7. Re-encoding guard, tuple uniqueness and freshness -/

abbrev Parser := Bytes → Option Record

def checkedDecode (encode : Witness → Option Bytes) (raw : Bytes → Option Witness)
    (bs : Bytes) : Option Witness :=
  match raw bs with
  | none => none
  | some w => if encode w = some bs then some w else none

theorem checkedDecode_spec {encode : Witness → Option Bytes} {raw : Bytes → Option Witness}
    {bs : Bytes} {w : Witness} :
    checkedDecode encode raw bs = some w ↔ raw bs = some w ∧ encode w = some bs := by
  unfold checkedDecode
  cases h : raw bs with
  | none => simp
  | some z =>
    by_cases e : encode z = some bs
    · simp [e]
      <;> intro he <;> subst w <;> exact e
    · simp [e]
      <;> intro he <;> subst w <;> exact e

def openRaw (o : Oracle) (c : Context) (read : Parser) (bs : Bytes) :=
  (read bs).bind (verify o c)

def verifyWith (o : Oracle) (c : Context) (read : Parser) :=
  checkedDecode (Coding.encodeRecord c) (openRaw o c read)

def verifyWire (o : Oracle) (c : Context) := verifyWith o c (Coding.parse o c)

theorem wire_sound {o : Oracle} {c : Context} {read : Parser} {bs : Bytes} {w : Witness}
    (h : verifyWith o c read bs = some w) : MRMValid o c w := by
  have hr : openRaw o c read bs = some w := (checkedDecode_spec.mp h).1
  unfold openRaw at hr
  cases e : read bs with
  | none => simp [e] at hr
  | some r =>
    rw [e] at hr
    exact verify_sound (show verify o c r = some w from hr)

theorem wire_unique {o : Oracle} {c : Context} {read read' : Parser}
    {bs bs' : Bytes} {w z : Witness}
    (h : verifyWith o c read bs = some w) (h' : verifyWith o c read' bs' = some z)
    (ht : tuple c w = tuple c z) : bs = bs' := by
  have hw := tuple_injective (wire_sound h) (wire_sound h') ht
  subst z
  exact Option.some.inj ((checkedDecode_spec.mp h).2.symm.trans (checkedDecode_spec.mp h').2)

/-- Completion depends on a successful encoding and an honest parse. These
    are premises here, never global axioms and never needed for wire_unique. -/
theorem verify_complete {o : Oracle} {c : Context} {w : Witness} {read : Parser}
    {bs : Bytes} (hv : MRMValid o c w)
    (he : Coding.encodeRecord c w = some bs)
    (hr : read bs = some (mkRecord c.profile w)) :
    verifyWith o c read bs = some w := by
  apply checkedDecode_spec.mpr
  refine ⟨?_, he⟩
  unfold openRaw
  rw [hr]
  exact verify_mkRecord o c w hv

/-- A decoder omitting the guard must implement this equivalence on *all*
    inputs, including malformed inputs. Equality is on internal witnesses. -/
def Equivalent (o : Oracle) (c : Context) (direct : Bytes → Option Witness) : Prop :=
  ∀ bs, direct bs = verifyWire o c bs

theorem direct_unique {o : Oracle} {c : Context} {direct : Bytes → Option Witness}
    (he : Equivalent o c direct) {a b : Bytes} {w z : Witness}
    (ha : direct a = some w) (hb : direct b = some z)
    (ht : tuple c w = tuple c z) : a = b := by
  rw [he a] at ha
  rw [he b] at hb
  exact wire_unique ha hb ht

/-- Ordinary freshness on the log of signing queries. -/
theorem freshness_preserved (c : Context) (queries : List Message) (x : Message)
    (hf : x ∉ queries) : messageMap c x ∉ queries.map (messageMap c) := by
  intro h
  obtain ⟨y, hy, he⟩ := List.mem_map.mp h
  exact hf ((message_map_injective c y x he) ▸ hy)

/-- Strong freshness on the successful signing log. No probability model. -/
theorem strong_freshness_preserved (o : Oracle) (c : Context)
    (log : List (Bytes × Witness))
    (honest : ∀ e ∈ log, verifyWire o c e.1 = some e.2)
    (bs : Bytes) (w : Witness) (h : verifyWire o c bs = some w)
    (hf : ∀ e ∈ log, e.1 ≠ bs) :
    tuple c w ∉ log.map (fun e => tuple c e.2) := by
  intro ht
  obtain ⟨e, he, eq⟩ := List.mem_map.mp ht
  exact hf e he (wire_unique (honest e he) h eq)

/-- A successful parse and verification cannot choose a different lift tag. -/
theorem accepted_lift {o : Oracle} {c : Context} {r : Record} {w : Witness}
    (h : verify o c r = some w) :
    r.liftAt = liftIndex w.sig.tail ∧ liftCount w.sig.tail ≤ c.profile.tag := by
  constructor
  · exact congrArg Record.liftAt (verify_canonical h).2.symm
  · exact lift_unique _ _ (valid_tail (verify_sound h))

theorem accepted_hint {o : Oracle} {c : Context} {r : Record} {w : Witness}
    (h : verify o c r = some w) :
    r.hint = makeHint ((view o c r.front).u.map (guess r.mode)) (w.message.b c.profile) := by
  rw [← (verify_canonical h).2]
  simp only [mkRecord, observations_agree (verify_sound h)]

/-- A public API returns the authenticated message only. The proof model
    keeps the full witness for extraction. -/
def authenticate (o : Oracle) (c : Context) (bs : Bytes) : Option Message :=
  (verifyWire o c bs).map Witness.message

theorem authenticate_sound {o : Oracle} {c : Context} {bs : Bytes} {x : Message}
    (h : authenticate o c bs = some x) :
    ∃ s : Signature, MRMValid o c ⟨x,s⟩ ∧ Coding.encodeRecord c ⟨x,s⟩ = some bs := by
  unfold authenticate at h
  cases e : verifyWire o c bs with
  | none => simp [e] at h
  | some w =>
    rw [e] at h
    have he : w.message = x := Option.some.inj h
    subst x
    exact ⟨w.sig, wire_sound e, (checkedDecode_spec.mp e).2⟩

/-! ### Proof boundary

The model trusts the public context and takes the underlying hash-to-point
operation as a parameter. MRMValid uses the base verifier's recovered
coordinates. No assumption of wire injectivity or of a perfect parser is
used by wire_unique, accepted_lift or either freshness lemma.

verify_mkRecord is unconditional for valid parsed witnesses. verify_complete
at the byte boundary requires success of encodeRecord and an honest parse.
Allocator.lean proves success for positive mass and sufficient budget.
Stream.lean bounds emitted bytes for successful tokenizations. Composition
through the full parser remains open. rans_roundtrip uses a known trace.
readSymbol_push separately proves one symbol lookup and state transition.

The claims are about this model. No equivalence with Rust, Python or C, security
game bound, sampler claim or side-channel claim follows from typechecking.
-/

end HBMR
