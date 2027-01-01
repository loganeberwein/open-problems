import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2194 : run (boxR T) 60 917504 1310720 131072 262144 90112 98304 0x30e030e41c0c390790830e70c1380c3907030e41e40e0c39e0420c39c03830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2195 : run (boxR T) 60 557056 1638400 32768 65536 90112 94208 0x32041c90c8107272041c80e41072021c39c90107241c3810720824209c390421c820908272727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
