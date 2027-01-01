import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5486 : run (boxR T) 60 851968 1769472 65536 65536 434176 442368 0x210c82704209e04209c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5487 : run (boxR T) 60 983040 1703936 65536 131072 434176 442368 0x30e0c390380e70c824070e0c39e0c3832430e0c39c10c38327904c04e013907803930c078070e40139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5488 : run (boxR T) 60 917504 1966080 131072 131072 434176 442368 0x30e0c3904320c9c10780701e70c3830e40701e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5489 : run (boxR T) 60 1310720 1310720 262144 262144 434176 442368 0x701e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
