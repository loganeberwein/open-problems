import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2167 : run (boxR T) 60 1507328 917504 65536 131072 90112 98304 0xc382701e02401c9c903830e4c30e0c3938070e024320c9c3900907270c3830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2168 : run (boxR T) 60 1638400 65536 65536 65536 90112 98304 0x2108703241e041c0e090879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2169 : run (boxR T) 60 1638400 196608 65536 65536 90112 94208 0x10c3830e41c320c90c3830e7830e0c3907030e0c39e70840c13830e7030e04c39e030e0c39c0c107830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
