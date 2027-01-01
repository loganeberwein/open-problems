import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2258 : run (boxR T) 60 2031616 917504 65536 131072 98304 106496 0x130824e00393830e093084e4c0c930c84e04c10790790380e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2259 : run (boxR T) 60 262144 1310720 262144 262144 98304 106496 0xe0930241c38209070e43204c39e082430e039c0c90c3830e7b0c3830e40c39c0701e0c3901304e780c3832704301e1ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
