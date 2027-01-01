import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p613 : run (boxS T true false) 60 4792320 3604480 73728 65536 28672 30720 0x13041e04c10790c38304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p614 : run (boxS T true false) 60 4792320 3604480 73728 65536 30720 32768 0x301e04c10790c3830e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p615 : run (boxS T true false) 60 4939776 3538944 73728 131072 28672 32768 0x30e0c3908270c3830e430e0c39e0c3830e4209c30e0c390c3830e79041c0e0390781070380e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
