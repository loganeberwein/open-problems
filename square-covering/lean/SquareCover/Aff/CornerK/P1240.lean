import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3315 : run (boxR T) 60 65536 1703936 65536 131072 245760 253952 0x10704e041c390c83270841e041c138070e4320c39c0c90790841c1380c9070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3316 : run (boxR T) 60 196608 1638400 65536 65536 245760 253952 0x10701e041c901c107804e7041c381070e4320c9e04c81324041e039c1070e0c390c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
