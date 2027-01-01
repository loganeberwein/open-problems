import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4161 : run (boxR T) 60 393216 1441792 131072 131072 311296 319488 0x20902708241e0824209c20908279041c1078107041e708241c0907820902708241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4162 : run (boxR T) 60 65536 1638400 65536 65536 311296 319488 0x203908270078301e430e04c1079e0c3830e401e0c079c30241e041c20908279041c13810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
