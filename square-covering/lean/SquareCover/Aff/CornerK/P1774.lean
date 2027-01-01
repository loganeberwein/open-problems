import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4698 : run (boxR T) 60 131072 262144 131072 262144 360448 368640 0x30e0c390c3830e708243209e03830e4209c30e0c39080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4699 : run (boxR T) 60 393216 262144 131072 262144 360448 368640 0x20930241e082409c2090790c3830e7041c381070e430e04c39e0830e41c20c90827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
