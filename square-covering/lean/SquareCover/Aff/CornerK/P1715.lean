import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4536 : run (boxR T) 60 1638400 393216 65536 131072 344064 352256 0xe0c908270824209e082421c210790241c21078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4537 : run (boxR T) 60 1769472 393216 65536 131072 344064 352256 0x1070241e02409c20908790c8324209c1038327810830e7084321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4538 : run (boxR T) 60 1966080 131072 131072 131072 344064 352256 0x107041e041c1079041c1078107041e7041c138107041e4130e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
