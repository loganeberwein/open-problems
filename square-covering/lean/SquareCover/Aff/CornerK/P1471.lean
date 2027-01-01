import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3916 : run (boxR T) 60 327680 1638400 65536 65536 294912 303104 0x1304e041c1390c3830e70c381304e430e0c39e041c1078107041e430e04c39c130e041c0790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3917 : run (boxR T) 60 294912 1769472 32768 65536 294912 299008 0x107041e0c83241c1079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3918 : run (boxR T) 60 360448 1769472 32768 65536 294912 299008 0xe10c3830e70c3830e4320c9e040e039c30e0c390c830e790c830e41c107830e0c390c832703241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
