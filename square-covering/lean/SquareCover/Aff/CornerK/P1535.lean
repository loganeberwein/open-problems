import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4076 : run (boxR T) 60 1638400 1441792 65536 131072 303104 311296 0x20908270241e080e421c30e0c1079080e79082420c9c1078210870c80e432039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4077 : run (boxR T) 60 1769472 1441792 65536 131072 303104 311296 0x10703840e09e083241c09079041c0e10382783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4078 : run (boxR T) 60 1966080 1179648 131072 131072 303104 311296 0x301e0c3904c13830e701c078301e41070421e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
