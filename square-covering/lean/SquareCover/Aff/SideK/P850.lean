import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2458 : run (boxR T) 60 524288 1572864 524288 524288 147456 155648 0x13201c3b032e0841c210783210c3830e7030e0c39ec1304e03209c1027bb083009ec23821320409cb080824209eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2459 : run (boxR T) 60 1179648 1310720 131072 262144 147456 155648 0x2090708241e021c84c03832780c3832701e41c0c870e0c3900e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
