import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1944 : run (boxR T) 60 589824 720896 65536 65536 65536 73728 0x107041c107807041e41072041c1079e01c041e0079010827808421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1945 : run (boxR T) 60 720896 655360 65536 131072 65536 73728 0x30e0c3901c10878107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1946 : run (boxR T) 60 655360 917504 131072 131072 65536 73728 0x4c1390270209080e7813041e40c380e410701e01079e001e10107879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1947 : run (boxR T) 60 851968 655360 65536 131072 65536 73728 0xe041c8304e4041c9c3901c078041c90090727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
