import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4368 : run (boxR T) 60 2031616 458752 65536 65536 327680 335872 0x20901c0780270e70420c9e0c8090270e430e02409c079c2090c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4369 : run (boxR T) 60 1703936 786432 131072 262144 327680 335872 0x107041e01c39041c10781070e7041c107830e410704e0c39e041c107830e410704e0c39c1070e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
