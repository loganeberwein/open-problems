import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p598 : run (boxS T true false) 60 9142272 1310720 294912 262144 24576 32768 0x30e041c10790c38107041e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p599 : run (boxS T true false) 60 9142272 1835008 294912 262144 24576 32768 0x30e041c10790c38107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p600 : run (boxS T true false) 60 5308416 1572864 589824 524288 32768 40960 0x32090704e0c3b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
