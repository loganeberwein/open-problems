import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5075 : run (boxR T) 60 1179648 786432 131072 262144 393216 401408 0x30e0c390c380701e70c38304e430e0c39e041c078107041e4304e0c39c070e04c13904c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5076 : run (boxR T) 60 1441792 655360 131072 131072 393216 401408 0x2090c827024209e0c8241c2107908407209c21078107041e70421c1078210704e410704e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
