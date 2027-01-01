import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2150 : run (boxR T) 60 393216 1310720 131072 262144 81920 90112 0xc90c381304e7082420139c2090780380e70824209e4132080e41c0c939e0830e4041e0079c32041c39041c810727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2151 : run (boxR T) 60 131072 1835008 131072 262144 81920 90112 0x20901c83272013241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2152 : run (boxR T) 60 393216 1703936 131072 131072 81920 90112 0x20c932041c8107241072041c9c901072041c90c810727270108278041e40824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
