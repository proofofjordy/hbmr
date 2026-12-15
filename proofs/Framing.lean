import Fields
namespace HBMR.Coding

def stateBytes (s : State) := u4 s.x ++ s.bytes

def frame (c : Context) (r : Record) (s : State) :=
  magic ++ u4 c.sender ++ [control c.profile r] ++ u2 r.ov.length ++ r.ov ++ stateBytes s

private theorem four_round (x : Nat) (hx : x < 4294967296) :
    read4 (oct (x / 65536 / 256)) (oct (x / 65536)) (oct (x/256)) (oct x) = x := by
  simp only [read4,read2,oct]
  omega

private theorem four_back (a b d e : Byte) : u4 (read4 a b d e) = [a,b,d,e] := by
  let x := read4 a b d e
  have ht : x / 65536 = read2 a b := by unfold x read4 read2; omega
  have hl : u2 x = [d,e] := by
    have hh : oct (x / 256) = d := by
      apply Fin.ext
      simp only [oct,x,read4,read2]
      omega
    have h : oct x = e := by
      apply Fin.ext
      simp only [oct,x,read4,read2]
      omega
    rw [u2,hh,h]
  change u2 (x / 65536) ++ u2 x = _
  rw [ht,hl,oct_pair]
  rfl

private def flags (p : Profile) (b : Byte) :=
  b.val < 32 ∧ b.val / 8 % 2 = p.tag ∧ b.val / 16 ≤ p.tag

private def mode (b : Byte) := modeOf (b.val / 2 % 4)

private theorem flags_read (p : Profile) (r : Record)
    (hl : p = .f512 → r.liftAt = none) :
    let b := control p r
    flags p b ∧ mode b = r.mode ∧ (b.val % 2 = 1 ↔ r.hint.isSome = true) ∧
      (16 ≤ b.val ↔ r.liftAt.isSome = true) := by
  rcases r with ⟨m,ov,f,h,j⟩
  change p = .f512 → j = none at hl
  cases p with
  | f512 =>
    rw [hl rfl]
    cases m <;> cases h <;> simp [flags,control,mode,Profile.tag,Mode.tag,modeOf,oct] <;> decide
  | f1024 => cases m <;> cases h <;> cases j <;> simp [flags,control,mode,Profile.tag,Mode.tag,modeOf,oct] <;> decide

private theorem flags_back (p : Profile) (b : Byte) (hb : flags p b)
    (ov : Bytes) (f : Front) (h : Option (List Nat)) (j : Option Nat)
    (hh : b.val % 2 = 1 ↔ h.isSome = true) (hj : 16 ≤ b.val ↔ j.isSome = true) :
    control p ⟨mode b,ov,f,h,j⟩ = b := by
  have hm : (mode b).tag = b.val / 2 % 4 := by
    unfold mode
    generalize he : b.val / 2 % 4 = n
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  apply Fin.ext
  simp only [control, oct, hm,← hh,← hj]
  unfold flags at hb
  split <;> split <;> omega

private def readA (p : Profile) (m : Mode) (u : Coeffs) (b : Byte) (s : State) :
    Option (Option (List Nat) × State) :=
  if b.val % 2 = 1 then do
    guard (u.length = p.d)
    let (js,v) ← readHint p m u s
    pure (some js,v)
  else pure (none,s)

private def readE (p : Profile) (b : Byte) (s : State) : Option (Option Nat × State) :=
  if 16 ≤ b.val then do
    let (hi,y) ← readUniform s
    let (lo,z) ← readUniform y
    let j := read2 hi lo
    guard (j < p.d)
    pure (some j,z)
  else pure (none,s)

private theorem readA_iff (p : Profile) (m : Mode) (u : Coeffs) (b : Byte)
    (s t : State) (h : Option (List Nat)) :
    readA p m u b s = some (h,t) ↔
      (b.val % 2 = 1 ↔ h.isSome = true) ∧ hintRead p m u h s t := by
  cases h <;> by_cases he : b.val % 2 = 1 <;>
    simp [readA,he,hintRead,guard,bind,pure,Option.bind_eq_some_iff] <;>
    split <;> simp [*,failure,Option.bind_eq_some_iff]

private theorem readE_iff (p : Profile) (b : Byte) (s t : State) (j : Option Nat) :
    readE p b s = some (j,t) ↔
      (16 ≤ b.val ↔ j.isSome = true) ∧ indexRead p j s t := by
  have h : readE p b s = if 16 ≤ b.val then
      (readIndex p s).map (fun x => (some x.1,x.2)) else some (none,s) := by
    unfold readE readIndex
    split
    · cases h₁ : readUniform s with
      | none => rfl
      | some v =>
        rcases v with ⟨hi,y⟩
        simp only [bind, Option.bind_some]
        cases h₂ : readUniform y with
        | none => rfl
        | some z =>
          rcases z with ⟨lo,v⟩
          by_cases hc : read2 hi lo < p.d <;> simp [hc,guard,failure]
    · rfl
  rw [h]
  cases j <;> split <;> simp [*,indexRead,Option.map_eq_some_iff]

-- Factor the two flag branches for reasoning about the existing parser.
private def scan (o : Oracle) (c : Context) (b : Byte) (ov : Bytes) (s : State) :
    Option Record := do
  let p := c.profile
  guard (L ≤ s.x ∧ s.x < 256*L)
  let row ← coeffRow p
  let (s2,t) ← readMany (readOne p row) p.n s
  let (pre,u) ← readMany (readOne p row) p.t t
  guard (normSq pre + normSq s2 ≤ p.limit)
  let f : Front := ⟨pre,s2⟩
  let (h,v) ← readA p (mode b) (view o c f).u b u
  let (j,z) ← readE p b v
  guard (z.x = L ∧ z.bytes = [])
  return ⟨mode b,ov,f,h,j⟩

private theorem guarded {P : Prop} [Decidable P] {α : Type} {x : α}
    {k : Unit → Option α} (h : (guard P >>= k) = some x) : P ∧ k () = some x := by
  by_cases e : P
  · exact ⟨e,by simpa [guard,e] using h⟩
  · simp [guard,e,failure] at h

private theorem scan_back {o : Oracle} {c : Context} {b : Byte} {ov : Bytes} {s : State}
    {r : Record} (hb : flags c.profile b) (h : scan o c b ov s = some r) :
    b = control c.profile r ∧ ov = r.ov ∧ fields o c r s := by
  unfold scan at h
  dsimp only at h
  obtain ⟨hn,h⟩ := guarded h
  obtain ⟨row,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨s2,t⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨pre,u⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,h⟩ := guarded h
  obtain ⟨⟨hint,v⟩,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨idx,z⟩,hj,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hz,h⟩ := guarded h
  cases h
  have ez : z = ⟨L,[]⟩ := by cases z; simp_all only
  subst z
  obtain ⟨ah,eh⟩ := (readA_iff _ _ _ _ _ _ _).mp hh
  obtain ⟨aj,ej⟩ := (readE_iff _ _ _ _ _).mp hj
  exact ⟨(flags_back _ b hb _ _ _ _ ah aj).symm,rfl,hn,row,t,u,v,hr,ha,hp,eh,ej⟩

private theorem scan_forward {o : Oracle} {c : Context} {s : State} {r : Record}
    (hl : c.profile = .f512 → r.liftAt = none)
    (hn : normSq r.front.pre + normSq r.front.s2 ≤ c.profile.limit)
    (hf : fields o c r s) : scan o c (control c.profile r) r.ov s = some r := by
  obtain ⟨_,hm,hh,hj⟩ := flags_read c.profile r hl
  obtain ⟨hs,row,t,u,v,hr,ha,hp,eh,ej⟩ := hf
  have h₁ := (readA_iff _ _ _ _ _ _ _).mpr ⟨hh,eh⟩
  have h₂ := (readE_iff _ _ _ _ _).mpr ⟨hj,ej⟩
  unfold Normal at hs
  simp only [scan,guard,ite_eq_left hs,pure,bind,Option.bind_some,hr,ha,hp,
    ite_eq_left hn,hm,h₁,h₂]
  simp

private theorem stream_back {o : Oracle} {c : Context} {b : Byte} {ov stream : Bytes}
    {r : Record} (h : parseStream o c b ov stream = some r) :
    ∃ s, b = control c.profile r ∧ ov = r.ov ∧ stream = stateBytes s ∧ fields o c r s := by
  unfold parseStream at h
  dsimp only at h
  obtain ⟨hb,h⟩ := guarded h
  obtain ⟨_,h⟩ := guarded h
  cases stream with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil => contradiction
    | cons x rest =>
      cases rest with
      | nil => contradiction
      | cons d rest =>
        cases rest with
        | nil => contradiction
        | cons e stack =>
          let s : State := ⟨read4 a x d e,stack⟩
          obtain ⟨hc,ho,hf⟩ := scan_back (o := o) (c := c) (s := s) (ov := ov)
            (b := b) (r := r) hb (by
              by_cases ha : b.val % 2 = 1 <;> by_cases hj : 16 ≤ b.val <;>
                simpa [scan,s,readA,readE,mode,ha,hj,bind,Option.bind_assoc] using h)
          exact ⟨s,hc,ho,by simp [s,stateBytes,four_back],hf⟩

private theorem stream_forward {o : Oracle} {c : Context} {s : State} {r : Record}
    (hl : c.profile = .f512 → r.liftAt = none)
    (hn : normSq r.front.pre + normSq r.front.s2 ≤ c.profile.limit)
    (ho : r.ov.length ≤ 65535 - cap c.profile r.mode)
    (hs : 4 + s.bytes.length ≤ c.profile.streamMax)
    (hf : fields o c r s) :
    parseStream o c (control c.profile r) r.ov (stateBytes s) = some r := by
  obtain ⟨hb,hm,_⟩ := flags_read c.profile r hl
  have hx : s.x < 4294967296 := Nat.lt_trans hf.1.2 (by decide)
  have hg : r.ov.length ≤ 65535 - cap c.profile (mode (control c.profile r)) ∧
      (stateBytes s).length ≤ c.profile.streamMax := by
    rw [hm]
    exact ⟨ho,by simp only [stateBytes,u4,u2,List.length_append,List.length_cons,List.length_nil]; omega⟩
  unfold mode at hg
  unfold flags at hb
  unfold parseStream
  dsimp only
  rw [show guard _ = some () from ite_eq_left hb]
  simp only [bind,Option.bind_some]
  rw [show guard _ = some () from ite_eq_left hg]
  simp only [Option.bind_some,stateBytes,u4,u2,List.cons_append,List.nil_append,four_round _ hx]
  have h := scan_forward hl hn hf
  by_cases ha : (control c.profile r).val % 2 = 1 <;>
    by_cases hj : 16 ≤ (control c.profile r).val <;>
    simpa [scan,readA,readE,mode,ha,hj,bind,Option.bind_assoc] using h

theorem parse_back {o : Oracle} {c : Context} {bs : Bytes} {r : Record}
    (h : parse o c bs = some r) : ∃ s, bs = frame c r s ∧ fields o c r s := by
  unfold parse at h
  obtain ⟨hh,h⟩ := guarded h
  have e := (List.take_append_drop 8 bs).symm
  rw [hh] at e
  cases he : bs.drop 8 with
  | nil => rw [he] at h; contradiction
  | cons ctrl rest =>
    cases rest with
    | nil => rw [he] at h; contradiction
    | cons hi rest =>
      cases rest with
      | nil => rw [he] at h; contradiction
      | cons lo data =>
        rw [he] at h e
        obtain ⟨hg,h⟩ := guarded h
        obtain ⟨s,hc,ho,hs,hf⟩ := stream_back h
        have hn : r.ov.length = read2 hi lo := by
          rw [← ho,List.length_take,Nat.min_eq_left hg]
        have hd : data = r.ov ++ stateBytes s := by
          rw [← ho,← hs,List.take_append_drop]
        refine ⟨s,?_,hf⟩
        rw [e,hc,hd,frame,hn,oct_pair]
        simp [List.append_assoc]

theorem parse_forward {o : Oracle} {c : Context} {s : State} {w : Witness}
    (hv : MRMValid o c w) (hs : 4 + s.bytes.length ≤ c.profile.streamMax)
    (hf : fields o c (mkRecord c.profile w) s) :
    parse o c (frame c (mkRecord c.profile w) s) = some (mkRecord c.profile w) := by
  let r := mkRecord c.profile w
  have hl : c.profile = .f512 → r.liftAt = none := by
    intro he
    have ht := valid_tail hv
    rw [he] at ht
    exact no_lift_512 _ ht
  have hn : normSq r.front.pre + normSq r.front.s2 ≤ c.profile.limit := by
    have he := valid_energy hv
    unfold Signature.energy at he
    dsimp only [r,mkRecord]
    omega
  have ho : r.ov.length ≤ 65535 - cap c.profile r.mode := by
    dsimp only [r,mkRecord,Message.ov]
    rw [List.length_drop]
    exact Nat.sub_le_sub_right hv.1 _
  have ho' : r.ov.length < 65536 := by omega
  have h₁ : (magic ++ u4 c.sender).length = 8 := by simp [magic,u4,u2]
  have h₂ : r.ov.length ≤ (r.ov ++ stateBytes s).length := by simp
  have h₃ := stream_forward hl hn ho hs hf
  change parse o c (frame c r s) = some r
  unfold parse frame
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.take_left' h₁,List.drop_left' h₁]
  simp only [u2,List.cons_append,List.nil_append,read2_u2 _ ho',guard,
    ite_eq_left h₂,List.take_left,List.drop_left,ite_true,bind,pure,Option.bind_some]
  exact h₃
end HBMR.Coding
