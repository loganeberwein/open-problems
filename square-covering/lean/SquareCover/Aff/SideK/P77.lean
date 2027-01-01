import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p225 : run (boxS T true false) 60 4497408 3538944 73728 131072 36864 40960 0x1c0780701e4130e04c39c070e0c390878107041e041c1390c832704c38130e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p226 : run (boxS T true false) 60 4644864 3473408 73728 65536 36864 38912 0x107041e041c107904c107813041e7041c1078107041e410704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p227 : run (boxS T true false) 60 4644864 3473408 73728 65536 38912 40960 0x701e01c079041c1078107041e701c0780701e4107041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p228 : run (boxS T true false) 60 4644864 3604480 73728 65536 36864 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p229 : run (boxS T true false) 60 4423680 3932160 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
