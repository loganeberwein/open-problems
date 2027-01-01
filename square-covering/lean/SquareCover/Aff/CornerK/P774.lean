import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2065 : run (boxR T) 60 393216 655360 131072 131072 81920 90112 0x108270409e0209c090827900e41c093830e0c3907083241e70c8421304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2066 : run (boxR T) 60 393216 917504 131072 131072 81920 90112 0x301e010790c10783041e70c38072430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2067 : run (boxR T) 60 655360 131072 131072 131072 81920 90112 0xc90704e0c3830e41c13901c810c83272704c13813024e4070e01079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
