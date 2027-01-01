import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p365 : run (boxS T true false) 60 9142272 1310720 294912 262144 24576 32768 0x30e041c10790c38107041e70c138107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p366 : run (boxS T true false) 60 9142272 1835008 294912 262144 24576 32768 0x304e041c10790c38107041e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p367 : run (boxS T true false) 60 5308416 1572864 589824 524288 32768 40960 0x30e0c907041e0c3b04c38e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p368 : run (boxS T true false) 60 6193152 1572864 294912 524288 32768 40960 0x30e0c390c3830e70c13830e4320c9e0c83241c13b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
