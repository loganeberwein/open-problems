import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2106 : run (boxR T) 60 131072 1310720 131072 262144 81920 90112 0x701e0390c38093024e7041c1027807041e40701e024c039079e04c138107041e41c1304e041c1087907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2107 : run (boxR T) 60 393216 1179648 131072 131072 81920 90112 0x30e0c39080e704c138209027041e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
