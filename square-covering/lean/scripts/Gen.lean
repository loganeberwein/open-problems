/- Generates the certificate files. Run: lake env lean --run scripts/Gen.lean -/
import SquareCover.Large.Checker
open SquareCover.Large

structure Box where
  t : Int
  x : Int
  y : Int
  dt : Int
  dx : Int
  dy : Int

def lit (v : Int) : String := if v < 0 then s!"({v})" else s!"{v}"
def Box.args (b : Box) : String :=
  s!"{lit b.t} {lit b.x} {lit b.y} {lit b.dt} {lit b.dx} {lit b.dy}"

structure St where
  files : Nat := 0
  cur : Array String := #[]
  curN : Nat := 0
  chunks : Nat := 0
  nodes : Array String := #[]
  nodeN : Nat := 0
  boxes : Nat := 0
  fail : Nat := 0

abbrev M := StateT St IO

def limit : Nat := 1200
def perFile : Nat := 24000
def dir : String := "SquareCover/Large/Data"

def flush : M Unit := do
  let s ← get
  if s.cur.isEmpty then return
  let body := "import SquareCover.Large.Checker\nset_option maxRecDepth 100000\n"
    ++ "namespace SquareCover.Large.Data\nopen SquareCover.Large\n\n"
    ++ String.intercalate "\n" s.cur.toList ++ "\nend SquareCover.Large.Data\n"
  IO.FS.writeFile s!"{dir}/F{s.files}.lean" body
  set { s with files := s.files + 1, cur := #[], curN := 0 }

/-- A finished subtree: either small (not yet emitted) or already a named `Good` fact. -/
inductive Res where
  | small (n : Nat)
  | named (name : String)

def emitChunk (kc : Bool) (b : Box) (n : Nat) : M String := do
  let s ← get
  let k := s.chunks
  let thm := s!"theorem c{k} : ver {kc} 60 {b.args} = true := by decide +kernel"
  let node := s!"theorem g{k} : Good {kc} {b.args} :=\n  ver_sound {kc} 60 _ _ _ _ _ _ Data.c{k} (by decide) (by decide) (by decide) (by decide) (by decide)"
  set { s with chunks := k + 1, cur := s.cur.push thm, curN := s.curN + n,
               nodes := s.nodes.push node }
  if (← get).curN ≥ perFile then flush
  return s!"g{k}"

def children (b : Box) : String × Int × Box × Box :=
  if b.dx ≤ 2 * b.dt && b.dy ≤ 2 * b.dt then
    let h := b.dt / 2
    ("t", h, { b with t := b.t - h, dt := h }, { b with t := b.t + h, dt := h })
  else if b.dy ≤ b.dx then
    let h := b.dx / 2
    ("x", h, { b with x := b.x - h, dx := h }, { b with x := b.x + h, dx := h })
  else
    let h := b.dy / 2
    ("y", h, { b with y := b.y - h, dy := h }, { b with y := b.y + h, dy := h })

partial def go (kc : Bool) (depth : Nat) (b : Box) : M Res := do
  modify fun s => { s with boxes := s.boxes + 1 }
  if accept kc b.t b.x b.y b.dt b.dx b.dy then return .small 1
  if depth ≥ 59 then
    modify fun s => { s with fail := s.fail + 1 }
    throw (IO.userError s!"failed box {kc} {b.args}")
  let (axis, h, l, r) := children b
  let a ← go kc (depth + 1) l
  let c ← go kc (depth + 1) r
  match a, c with
  | .small n, .small m =>
    if n + m + 1 ≤ limit then return .small (n + m + 1)
  | _, _ => pure ()
  let force (bx : Box) (res : Res) : M String :=
    match res with
    | .small n => emitChunk kc bx n
    | .named s => pure s
  let na ← force l a
  let nc ← force r c
  let s ← get
  let k := s.nodeN
  let node := s!"theorem n{k} : Good {kc} {b.args} :=\n  good_split_{axis} {kc} _ _ _ _ _ _ {lit h} (by decide) {na} {nc}"
  set { s with nodeN := k + 1, nodes := s.nodes.push node }
  return .named s!"n{k}"

def rootBox (kc : Bool) (b : Box) : M String := do
  match ← go kc 0 b with
  | .small n => emitChunk kc b n
  | .named s => pure s

/- Grid: `t` in four cells from `61/2048`, `x` and `y` in cells of width `1/4`. -/
def t0 : Int := 61 * 2097152
def ht : Int := 197 * 1048576
def w : Int := 536870912
def ybot : Int := -3221225472

def fold (rule : String) (mk : String → String) (names : List String) : M String := do
  match names with
  | [] => throw (IO.userError "empty")
  | a :: rest =>
    let mut acc := a
    for b in rest do
      let s ← get
      let k := s.nodeN
      set { s with nodeN := k + 1,
                   nodes := s.nodes.push s!"def {mk s!"m{k}"} := {rule} {acc} {b}" }
      acc := s!"m{k}"
    return acc

def run (kc : Bool) (xlo : Int) (nx : Nat) : M String := do
  let mut ts := []
  for i in [0:4] do
    let mut xs := []
    for j in [0:nx] do
      let mut ys := []
      for k in [0:9] do
        let b : Box := ⟨t0 + ht + 2 * ht * i, xlo + w + 2 * w * j, ybot + w + 2 * w * k, ht, w, w⟩
        let n ← rootBox kc b
        let s ← get
        let q := s.nodeN
        set { s with nodeN := q + 1, nodes := s.nodes.push s!"def m{q} := Range.of_good {n}" }
        ys := ys ++ [s!"m{q}"]
        IO.println s!"kind {kc} t {i} x {j} y {k}: boxes {(← get).boxes}"
      xs := xs ++ [← fold "Range.merge_y" id ys]
    ts := ts ++ [← fold "Range.merge_x" id xs]
  fold "Range.merge_t" id ts

def main : IO Unit := do
  IO.FS.createDirAll dir
  let act : M Unit := do
    let s ← run false 0 4
    let c ← run true ybot 9
    flush
    let st ← get
    let imports := String.join ((List.range st.files).map fun i => s!"import SquareCover.Large.Data.F{i}\n")
    let body := "import SquareCover.Large.Range\n" ++ imports
      ++ "set_option maxRecDepth 100000\nnamespace SquareCover.Large\n\n"
      ++ String.intercalate "\n" st.nodes.toList
      ++ s!"\n\ndef region_S := {s}\ndef region_C := {c}\n\nend SquareCover.Large\n"
    IO.FS.writeFile "SquareCover/Large/Tree.lean" body
    IO.println s!"boxes {st.boxes} chunks {st.chunks} files {st.files} nodes {st.nodeN}"
  let _ ← act.run {}
