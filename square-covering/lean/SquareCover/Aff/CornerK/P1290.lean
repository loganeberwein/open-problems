import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3457 : run (boxR T) 60 1441792 262144 131072 262144 262144 270336 0x90827024209e0824070e0c39c2090c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3458 : run (boxR T) 60 1179648 786432 131072 262144 262144 270336 0xe09009c0278070e70c38241070841e0c39e04c380c39070241e420c39c30e0241c09390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3459 : run (boxR T) 60 1441792 655360 131072 131072 262144 270336 0x1304e0830e409c20c390790830e704c13820c39070830e41e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
