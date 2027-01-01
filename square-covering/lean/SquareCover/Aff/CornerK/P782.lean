import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2084 : run (boxR T) 60 1179648 917504 131072 131072 81920 90112 0x30e0c107904209c00787807041e7041c0902780421e4209021c80701e704e04209c20901c8279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2085 : run (boxR T) 60 1376256 655360 65536 131072 81920 90112 0x107041e0c80e0c39308324e4209c30e0c390790c13809027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2086 : run (boxR T) 60 1507328 655360 65536 131072 81920 90112 0x9070107240c9e03830e41c30e04c0c3939079041c090327813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
