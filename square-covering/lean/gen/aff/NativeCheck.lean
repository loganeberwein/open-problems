import SquareCover.Aff.Check
open SquareCover.Aff
def codeOf (s : String) : Nat := s.foldr (fun c n => 4 * n + (c.toNat - 48)) 0
def hexd (b : UInt8) : Nat := if b ≥ 97 then b.toNat - 87 else b.toNat - 48
partial def hexR (b : ByteArray) (i n : Nat) : Nat :=
  if n ≤ 12 then Id.run do
    let mut v := 0
    for j in [i:i+n] do v := v * 16 + hexd b[j]!
    return v
  else let h := n / 2; (hexR b i h) <<< (4 * (n - h)) ||| hexR b (i + h) (n - h)
def hex (s : String) : Nat := hexR s.toUTF8 0 s.utf8ByteSize
def loadT (f : String) : IO Tab := do
  let l := (← IO.FS.lines f).map hex
  return ⟨l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, (List.range 7).map fun j => (List.range 7).map fun i => (l[6+14*j+2*i]!, l[7+14*j+2*i]!)⟩
def one (T : Tab) (l : String) : Bool := match (l.splitOn " ") with
  | [kx, ky, x, y, w, v, ta, tb, s] =>
    let b := if tb.toNat! ≤ 65536 then boxS T (kx == "1") (ky == "1") else boxR T
    run b 60 x.toNat! y.toNat! w.toNat! v.toNat! ta.toNat! tb.toNat! (codeOf s) (fun c => c == 0)
  | _ => false
def main (a : List String) : IO Unit := do
  let T ← loadT a[0]!
  let ls := (← IO.FS.lines a[1]!)
  let st := a[2]!.toNat!; let of := a[3]!.toNat!
  let mut bad := 0; let mut n := 0; let mut lv := 0
  for i in [0:ls.size] do
    if i % st == of then
      n := n + 1; lv := lv + (ls[i]!.splitOn " ").getLast!.foldl (fun n c => if c == '0' then n + 1 else n) 0
      unless one T ls[i]! do bad := bad + 1; if bad < 6 then IO.println s!"BAD {i} {(ls[i]!).take 90}"
  IO.println s!"roots {n} leaves {lv} bad {bad}"
