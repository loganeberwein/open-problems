import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5231 : run (boxR T) 60 1900544 917504 65536 131072 409600 417792 0x30e0c3903830e70c8430e0c079e0c832430e0c39c10c078072790241c0e0390827820390270c1383041e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5232 : run (boxR T) 60 2031616 917504 65536 131072 409600 417792 0x1303830e41e00e41c30e0c3900e790c107813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5233 : run (boxR T) 60 131072 1310720 131072 262144 409600 417792 0x30e0901c3830e7082430e09e04c3830e40870e01c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
