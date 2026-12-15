import Framing
import Equation

namespace HBMR
open Coding

/-- The stream guard is a theorem for this encoder on all valid witnesses. -/
private theorem encoded_frame {c : Context} {o : Oracle} {w : Witness} {ts : List Interval}
    (hv : MRMValid o c w) (ht : tokens c.profile w = some ts) :
    encodeRecord c w = some (frame c (mkRecord c.profile w) (emit ts)) := by
  have hg := stream_guard hv ht
  have hn := valid_energy hv
  obtain ⟨hb,hp,hs,hd,_⟩ := hv
  simp [encodeRecord,guard,hb,hn,hp,hs,hd,ht,hg,frame,stateBytes,List.append_assoc]

/-- No oracle laws, encoder-success premise, or parser hypothesis. The byte
    string exists and is the only input parsed as this canonical record. -/
theorem codec_exact {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w) :
    ∃ bs, encodeRecord c w = some bs ∧
      ∀ raw, parse o c raw = some (mkRecord c.profile w) ↔ raw = bs := by
  obtain ⟨ts,ht,hf⟩ := fields_exact hv
  refine ⟨_,encoded_frame hv ht,?_⟩
  intro raw
  constructor
  · intro h
    obtain ⟨s,he,hs⟩ := parse_back h
    rw [he,(hf s).mp hs]
  · rintro rfl
    exact parse_forward hv (stream_guard hv ht) ((hf _).mpr rfl)

theorem wire_complete {o : Oracle} {c : Context} {w : Witness} (hv : MRMValid o c w) :
    ∃ bs, encodeRecord c w = some bs ∧ verifyWire o c bs = some w := by
  obtain ⟨bs,he,hp⟩ := codec_exact hv
  exact ⟨bs,he,verify_complete hv he ((hp bs).mpr rfl)⟩

/-- Direct verification uses the concrete byte parser and the parsed-record
    checks, including the hint, lift and payload checks. It never emits bytes. -/
def verifyDirect (o : Oracle) (c : Context) := openRaw o c (parse o c)

theorem direct_equivalent (o : Oracle) (c : Context) : Equivalent o c (verifyDirect o c) := by
  intro bs
  change openRaw o c (parse o c) bs =
    checkedDecode (encodeRecord c) (openRaw o c (parse o c)) bs
  unfold checkedDecode
  cases h : openRaw o c (parse o c) bs with
  | none => rfl
  | some w =>
    obtain ⟨r,hp,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hv,hm⟩ := verify_canonical hr
    obtain ⟨raw,he,hf⟩ := codec_exact hv
    rw [← hm] at hp
    rw [(hf bs).mp hp]
    simp [he]

theorem wire_iff {o : Oracle} {c : Context} {w : Witness} {bs : Bytes} :
    verifyWire o c bs = some w ↔ MRMValid o c w ∧ encodeRecord c w = some bs := by
  constructor
  · exact fun h => ⟨wire_sound h,(checkedDecode_spec.mp h).2⟩
  · rintro ⟨hv,he⟩
    obtain ⟨raw,hg,h⟩ := wire_complete hv
    rw [he] at hg
    cases hg
    exact h

/-- From the signing equation to both byte verifiers and the public API.
    Both integer polynomials and the original salt are recovered exactly. -/
theorem preimage_roundtrip {o : Oracle} {c : Context} {w : Witness} {rho : Coeffs}
    (ho : o.Sized) (h : Preimage o c w rho) :
    (view o c w.sig.front).rho = rho ∧
      ∃ bs, encodeRecord c w = some bs ∧ verifyWire o c bs = some w ∧
        verifyDirect o c bs = some w ∧ authenticate o c bs = some w.message := by
  obtain ⟨hv,hr⟩ := preimage_valid ho h
  obtain ⟨bs,he,hb⟩ := wire_complete hv
  exact ⟨hr,bs,he,hb,(direct_equivalent o c bs).trans hb,by simp [authenticate,hb]⟩

theorem authenticate_iff {o : Oracle} {c : Context} {bs : Bytes} {x : Message}
    (ho : o.Sized) : authenticate o c bs = some x ↔
      ∃ s rho, Preimage o c ⟨x,s⟩ rho ∧ encodeRecord c ⟨x,s⟩ = some bs := by
  constructor
  · intro h
    obtain ⟨s,hv,he⟩ := authenticate_sound h
    exact ⟨s,_,valid_preimage hv,he⟩
  · rintro ⟨s,rho,h,he⟩
    have hb := wire_iff.mpr ⟨(preimage_valid ho h).1,he⟩
    simp [authenticate,hb]

/-- Strong freshness with the honest log specified solely on the signing side. -/
theorem fresh_from_signing_log (o : Oracle) (c : Context) (ho : o.Sized)
    (log : List (Bytes × Witness))
    (signed : ∀ e ∈ log, (∃ rho, Preimage o c e.2 rho) ∧ encodeRecord c e.2 = some e.1)
    (bs : Bytes) (w : Witness) (h : verifyDirect o c bs = some w)
    (hf : ∀ e ∈ log, e.1 ≠ bs) :
    Preimage o c w (view o c w.sig.front).rho ∧ tuple c w ∉ log.map (fun e => tuple c e.2) := by
  rw [direct_equivalent o c bs] at h
  refine ⟨valid_preimage (wire_sound h),strong_freshness_preserved o c log ?_ bs w h hf⟩
  intro e he
  obtain ⟨hv,hb⟩ := signed e he
  exact wire_iff.mpr ⟨(valid_iff_preimage ho).mpr hv,hb⟩
end HBMR
