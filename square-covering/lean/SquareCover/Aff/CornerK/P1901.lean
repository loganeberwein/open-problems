import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5026 : run (boxR T) 60 851968 1638400 65536 65536 385024 393216 0xe0c107903830e70c3832430e0c9e04c3832430e0c9c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5027 : run (boxR T) 60 851968 1769472 65536 65536 385024 393216 0x30e041c10790c383041e7041c3830e41070e0c9e041c3830e41070e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5028 : run (boxR T) 60 983040 1638400 65536 65536 385024 393216 0x907080e4209e03830e420c39c30e041c1390c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
