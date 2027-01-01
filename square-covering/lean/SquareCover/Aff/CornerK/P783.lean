import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2087 : run (boxR T) 60 1376256 917504 65536 131072 81920 90112 0x30e02409c39030e0c39c0c3832780901c380870e701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2088 : run (boxR T) 60 1507328 851968 65536 65536 81920 86016 0x1040c39c103830e78087021e708410c3830e70c841320c1079e021c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2089 : run (boxR T) 60 1507328 851968 65536 65536 86016 90112 0x8702409e0c900e4c0c39027830e0930c3824e70c810724130e0c8241c0279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2090 : run (boxR T) 60 1507328 983040 65536 65536 81920 90112 0x7010724041c9e0c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
