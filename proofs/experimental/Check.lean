import experimental.GridSalt
open HBMR HBMR.GridSalt

private def checkEdge (p : Profile) (m : Mode) : Bool :=
  let rho := List.replicate p.gam (12288 : Int)
  let body := List.replicate (capacity p m + 1) (oct 42)
  let allOnes := List.replicate (slots p) (m.levels - 1)
  decode p m (pack p m rho body) [oct 42] == some (rho,body) &&
    (decode p m allOnes []).isNone

#guard checkEdge .f512 .m00
#guard checkEdge .f1024 .m11
#print axioms HBMR.GridSalt.width_minimal
#print axioms HBMR.GridSalt.rank_spec
#print axioms HBMR.GridSalt.unrank_spec
#print axioms HBMR.GridSalt.decode_iff
#print axioms HBMR.GridSalt.recover_packed
