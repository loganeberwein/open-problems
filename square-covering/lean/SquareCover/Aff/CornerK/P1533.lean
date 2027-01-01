import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4072 : run (boxR T) 60 1507328 1703936 65536 131072 303104 311296 0x1082704209e0824209c1082790830e40c9c20c39027830e0c904c1380701e7082430e01c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4073 : run (boxR T) 60 1441792 1966080 131072 131072 303104 311296 0x2090704e04c382090704e420c9c20c908279041c07820c9027041e70c3810270e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
