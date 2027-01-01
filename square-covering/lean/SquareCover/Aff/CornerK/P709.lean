import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1893 : run (boxR T) 60 1245184 720896 65536 65536 65536 73728 0x10430e0c39c0c380701e780c3827030e1e7041c8410c830e701e030e1c10879e040721c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1894 : run (boxR T) 60 1179648 917504 131072 131072 65536 73728 0x204c139041c10721041c8780701e70c138213041e410701e021c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
