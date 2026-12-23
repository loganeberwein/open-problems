import Book.Encoding
import Std.Sat.CNF.Dimacs

/-- Write the 28 formulas as DIMACS files into `cnf/`. -/
def main : IO Unit := do
  IO.FS.createDirAll "cnf"
  for D in List.range 28 do
    IO.FS.writeFile s!"cnf/d{D}.cnf" (Book.formula D).dimacs
    IO.println s!"D={D} written"
