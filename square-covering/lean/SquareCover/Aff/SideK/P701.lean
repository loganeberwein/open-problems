import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2020 : run (boxR T) 60 655360 1966080 131072 131072 65536 73728 0x320903272082404e09c0c90790107241c820079041c8041e70e70241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2021 : run (boxR T) 60 851968 1638400 65536 65536 65536 73728 0x41e101087801e708409c81070241e409072084209c9e030421e0079041c20908278041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2022 : run (boxR T) 60 851968 1769472 65536 65536 65536 73728 0x1c138041e41087201c1079e041c0e101078279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2023 : run (boxR T) 60 983040 1703936 65536 131072 65536 73728 0x3041e0079041c1383041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
