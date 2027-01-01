import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p657 : run (boxS T true false) 60 7667712 3670016 589824 524288 32768 40960 0xc3830e430e0c39c30e0c390c3830e7b0301e04c10790c3830e701c078107041e413041e04c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p658 : run (boxS T true false) 60 8552448 3670016 294912 524288 32768 40960 0x1c07830e0c39070c383241e4107041e041c1079c30e04c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
