import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p147 : run (boxS T true false) 60 4460544 3735552 36864 65536 16384 18432 0x13041e041c10790c38304e7041c13810704e421e041c1078107041e4130e04c39c130e04c390790841c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p148 : run (boxS T true false) 60 4534272 3702784 36864 32768 16384 18432 0x30e0c390c3830e70c3830e421e0c3830e430e0c39c30e0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
