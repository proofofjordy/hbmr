import Inverse
import Tables

namespace HBMR.Coding

private theorem coeff_back {p : Profile} {row : List Nat} {x : Int}
    {s t : State} (hs : Normal s) (h : readOne p row s = some (x,t))
    (hx : x.natAbs ≤ p.bound) :
    Normal t ∧ ∃ ts, coeffTokens p row x = some ts ∧ s = put ts t := by
  unfold readOne at h
  obtain ⟨⟨j,v⟩,hj,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hn,i,hi,he⟩ := symbol_back hs hj
  dsimp only at h
  split at h
  · rename_i e
    subst j
    obtain ⟨⟨a,w⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,y⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hw,ea⟩ := uniform_back hn ha
    obtain ⟨hy,eb⟩ := uniform_back hw hb
    refine ⟨hy,[i,byteInterval a,byteInterval b],?_,?_⟩
    · simp [coeffTokens,guard,hx,escape_unique _ _ _ hz,hi]
    · rw [he,ea,eb]; rfl
  · obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨hn,[i],by simp [coeffTokens,guard,hx,escape_unique _ _ _ hz,hi],he⟩

theorem coeff_path (p : Profile) {row : List Nat} (hr : Row 65536 2050 row)
    (x : Int) (hx : x.natAbs ≤ p.bound) :
    ∃ ts, coeffTokens p row x = some ts ∧ Exact (readOne p row) x ts := by
  have h := coeff_roundtrip p x hx
  suffices ∃ ts, coeffTokens p row x = some ts ∧
      ∀ t, Normal t → Normal (put ts t) ∧ readOne p row (put ts t) = some (x,t) by
    obtain ⟨ts,he,hf⟩ := this
    refine ⟨ts,he,hf,?_⟩
    intro s t hs hr
    obtain ⟨hn,is,hi,e⟩ := coeff_back hs hr hx
    rw [he] at hi
    cases hi
    exact ⟨hn,e⟩
  cases e : coeffCode p x with
  | direct j =>
    rw [e] at h
    have hj : j ≤ 2048 := by
      by_cases b : j ≤ 2048
      · exact b
      · simp [readCoeff,b] at h
    obtain ⟨i,hi⟩ := interval_ready hr (Or.inr rfl) (show j < 2050 by omega)
    refine ⟨[i],by simp [coeffTokens,guard,hx,e,hi],?_⟩
    intro t ht
    refine ⟨push_normal i (interval_spec hi).1 t ht,?_⟩
    simp [readOne,readSymbol_push hi ht,show j ≠ 2049 by omega,h]
  | escape a b =>
    rw [e] at h
    obtain ⟨i,hi⟩ := interval_ready hr (Or.inr rfl) (show 2049 < 2050 by decide)
    refine ⟨[i,byteInterval a,byteInterval b],by simp [coeffTokens,guard,hx,e,hi],?_⟩
    intro t ht
    have hb := push_normal _ (uniform_allowed b) _ ht
    have ha := push_normal _ (uniform_allowed a) _ hb
    refine ⟨push_normal _ (interval_spec hi).1 _ ha,?_⟩
    simp [readOne,readSymbol_push hi ha,readUniform_push a _ hb,readUniform_push b _ ht,h]

private theorem cons_path {α : Type} {read : Reader α} {more : Reader (List α)}
    {x : α} {xs : List α} {ts us : List Interval}
    (a : Exact read x ts) (b : Exact more xs us) :
    Exact (fun s => do
      let (y,t) ← read s
      let (ys,v) ← more t
      return (y::ys,v)) (x::xs) (ts ++ us) := by
  constructor
  · intro t ht
    rw [put_append]
    obtain ⟨hb,eb⟩ := b.forward _ ht
    obtain ⟨ha,ea⟩ := a.forward _ hb
    exact ⟨ha,by simp [ea,eb]⟩
  · intro s t hs h
    obtain ⟨⟨y,v⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ys,z⟩,hz,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hv,e⟩ := a.backward _ _ hs hy
    obtain ⟨hn,e'⟩ := b.backward _ _ hv hz
    exact ⟨hn,by rw [put_append,e,e']⟩

theorem many_path (p : Profile) {row : List Nat} (hr : Row 65536 2050 row)
    (xs : Coeffs) (hx : ∀ x ∈ xs, x.natAbs ≤ p.bound) :
    ∃ cs, xs.mapM (coeffTokens p row) = some cs ∧
      Exact (readMany (readOne p row) xs.length) xs cs.flatten := by
  induction xs with
  | nil =>
    refine ⟨[],by simp,fun t ht => ⟨ht,rfl⟩,?_⟩
    intro s t hs h
    cases h
    exact ⟨hs,rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    obtain ⟨ts,he,ha⟩ := coeff_path p hr x hx.1
    obtain ⟨cs,hc,hb⟩ := ih hx.2
    refine ⟨ts::cs,by simp [he,hc],?_⟩
    rw [List.flatten_cons,List.length_cons]
    exact cons_path ha hb

theorem hint_path (p : Profile) (m : Mode) (u : Coeffs) (b : List Nat)
    (hl : u.length = b.length) (hb : ∀ j ∈ b, j < m.levels) :
    ∃ ts, hintTokens p m u b = some ts ∧ Exact (readHint p m u) b ts := by
  induction u generalizing b with
  | nil =>
    cases b with
    | cons => simp at hl
    | nil =>
      refine ⟨[],by simp [hintTokens,guard],fun t ht => ⟨ht,rfl⟩,?_⟩
      intro s t hs h
      cases h
      exact ⟨hs,rfl⟩
  | cons v vs ih =>
    cases b with
    | nil => simp at hl
    | cons j js =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [List.forall_mem_cons] at hb
      obtain ⟨row,hr,hrow⟩ := hint_ready p m v
      obtain ⟨i,hi⟩ := interval_ready hrow (Or.inl rfl) hb.1
      obtain ⟨ts,he,ha⟩ := ih js hl hb.2
      refine ⟨i::ts,?_,?_⟩
      · simp [hintTokens,guard,hl] at he
        simp [hintTokens,guard,hl,hr,hi,he]
      · have step := cons_path (symbol_exact hi) ha
        have e : readHint p m (v::vs) = (fun s => do
            let (a,t) ← readSymbol 4096 row s
            let (as',z) ← readHint p m vs t
            return (a::as',z)) := by
          funext s
          simp [readHint,hr]
        rw [e]
        exact step

theorem oct_pair (a b : Byte) : u2 (read2 a b) = [a,b] := by
  have h : oct (read2 a b / 256) = a := by
    apply Fin.ext
    simp only [oct,read2]
    omega
  have l : oct (read2 a b) = b := by
    apply Fin.ext
    simp only [oct,read2]
    omega
  rw [u2,h,l]

def readIndex (p : Profile) (s : State) : Option (Nat × State) := do
  let (hi,y) ← readUniform s
  let (lo,z) ← readUniform y
  let j := read2 hi lo
  guard (j < p.d)
  pure (j,z)

theorem index_path (p : Profile) (j : Nat) (hj : j < p.d) :
    Exact (readIndex p) j ((u2 j).map byteInterval) := by
  have hb : j < 65536 := Nat.lt_trans hj (by cases p <;> decide)
  constructor
  · intro t ht
    have hl := push_normal _ (uniform_allowed (oct j)) t ht
    have hh := push_normal _ (uniform_allowed (oct (j/256))) _ hl
    refine ⟨hh,?_⟩
    simp [readIndex,u2,readUniform_push _ _ hl,readUniform_push _ _ ht,
      read2_u2 j hb,guard,hj]
  · intro s t hs h
    unfold readIndex at h
    obtain ⟨⟨a,y⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,z⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hy,ea⟩ := uniform_back hs ha
    obtain ⟨hz,eb⟩ := uniform_back hy hb
    exact ⟨hz,by rw [oct_pair,ea,eb]; rfl⟩
end HBMR.Coding
