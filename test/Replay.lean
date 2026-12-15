import HBMR
open HBMR
def ints (s : String) : List Int := if s.isEmpty then [] else (s.splitOn " ").map String.toInt!
def bytes (s : String) : Bytes := (ints s).map fun x => oct x.toNat
def runTest (path : String) : IO Unit := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let p := if lines[0]! = "512" then Profile.f512 else Profile.f1024
  let h := ints lines[2]!
  let chain := bytes lines[3]!
  if ha : chain.length = 32 then
    if hb : h.length = p.n then
      if hc : ∀ x ∈ h, 0 ≤ x ∧ x < 12289 then
        let c : Context := ⟨p,chain,1,h,ha,by decide,hb,hc⟩
        let x : Message := ⟨Coding.modeOf lines[1]!.toNat!, bytes lines[4]!⟩
        let s1 := ints lines[5]!
        let w : Witness := ⟨x,⟨⟨s1.take p.t,ints lines[6]!⟩,s1.drop p.t⟩⟩
        let bs := bytes lines[7]!
        let rho := ints lines[8]!
        let first := ints lines[9]!
        let mask := ints lines[10]!
        let m2 := bytes lines[11]!
        let m1pack := bytes lines[12]!
        let salt := bytes lines[13]!
        let o : Oracle := ⟨fun r b =>
          if r = p.lam ∧ b = domain 72 49 p ++ salt ++ m1pack ++ m2 then first
          else if r = p.n-p.lam ∧ b = domain 72 50 p ++ pack14 first then mask
          else []⟩
        unless msg2 c x == m2 && pack14 (msg1 p x) == m1pack && pack14 rho == salt do
          throw (IO.userError "transcript mismatch")
        unless Coding.encodeRecord c w == some bs do throw (IO.userError "encoding mismatch")
        unless verifyWire o c bs == some w do throw (IO.userError "opening mismatch")
        unless verifyWire o c (bs ++ [oct 0]) == none do throw (IO.userError "trailing data")
        IO.println s!"{path} OK"
        return
  throw (IO.userError "context mismatch")
def main (args : List String) : IO Unit := args.forM runTest
