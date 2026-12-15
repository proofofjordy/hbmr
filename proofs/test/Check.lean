import Complete
open HBMR

-- The two equal-distance and adjacent contexts from section 3.
#guard guess .m11 192 == 0
#guard guess .m11 193 == 1
#guard liftIndex [0,6144,-6145] == some 2
#guard liftIndex [-6144,6144] == none
#guard restore (some 0) [-6144] == [6145]
#guard restore (some 0) [6144] == [-6145]
#guard checkedUnpack .f512 .m00 (symbols .f512 .m00 []) [oct 0] == none
#guard checkedUnpack .f1024 .m11 (symbols .f1024 .m11 []) [] == some []
#print axioms HBMR.payload_roundtrip
#print axioms HBMR.message_map_injective
#print axioms HBMR.verify_mkRecord
#print axioms HBMR.Coding.rans_roundtrip
#print axioms HBMR.Coding.readSymbol_push
#print axioms HBMR.verify_complete
#print axioms HBMR.wire_unique
#print axioms HBMR.authenticate_sound
#print axioms HBMR.strong_freshness_preserved
#print axioms HBMR.wire_equation
#print axioms HBMR.hash1_input_injective
#print axioms HBMR.Coding.rowFor_success
#print axioms HBMR.Coding.stream_guard
#print axioms HBMR.Coding.coeff_ready
#print axioms HBMR.Coding.hint_ready
#print axioms HBMR.Coding.push_pop
#print axioms HBMR.Coding.tokens_total
#print axioms HBMR.valid_iff_preimage
#print axioms HBMR.codec_exact
#print axioms HBMR.wire_complete
#print axioms HBMR.wire_iff
#print axioms HBMR.direct_equivalent
#print axioms HBMR.preimage_roundtrip
#print axioms HBMR.authenticate_iff
#print axioms HBMR.fresh_from_signing_log
