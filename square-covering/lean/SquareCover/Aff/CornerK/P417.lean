import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1134 : run (boxS T true true) 60 589824 589824 589824 589824 8192 16384 0x107041e0430e0c39c10c3830e7b041c2090827810c3830e7082430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1135 : run (boxS T true true) 60 589824 1769472 589824 589824 8192 16384 0x107041e041c107b041c209082781070824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1136 : run (boxS T true true) 60 1769472 1179648 589824 1179648 8192 16384 0x107041e041c107b041c1078107041ee041c107810c3830e70430e0c39ec107041e0430e0c39c10c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
