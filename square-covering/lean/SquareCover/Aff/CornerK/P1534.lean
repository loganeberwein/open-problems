import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4074 : run (boxR T) 60 1638400 1179648 65536 131072 303104 311296 0x20c90830e704209e08421c320390c80e790830e430e0c39c20c90c830e782090c380e70c380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4075 : run (boxR T) 60 1769472 1179648 65536 131072 303104 311296 0x107038240e09e01c10790840e09c0e090c3830e78108704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
