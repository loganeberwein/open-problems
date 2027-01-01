import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4359 : run (boxR T) 60 1441792 786432 131072 262144 327680 335872 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4360 : run (boxR T) 60 1638400 131072 65536 131072 327680 335872 0x10c8701e041c0790c3830e41c320c90827830e0c390380e70c8430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
