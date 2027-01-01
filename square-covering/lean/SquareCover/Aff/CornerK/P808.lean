import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2157 : run (boxR T) 60 917504 786432 131072 262144 90112 98304 0xc3901c0780701e7030e4070421e1e013820c93084e41c0c3930c3830e4209e04c2107901c2090827808421e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2158 : run (boxR T) 60 1179648 262144 131072 262144 90112 98304 0x10c8701e041c09079024c1382090704e7041304e04c0939e01072430e03241c39c10c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
