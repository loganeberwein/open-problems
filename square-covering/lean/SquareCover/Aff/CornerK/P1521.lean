import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4042 : run (boxR T) 60 196608 2031616 65536 65536 307200 311296 0x320c3907041e0c3830e4320c9c1079041c1078107041e7041c3810704e430e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4043 : run (boxR T) 60 327680 1638400 65536 65536 303104 311296 0x30e0c390c830e70c3830e4209e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4044 : run (boxR T) 60 327680 1769472 65536 65536 303104 307200 0x320c907041e0c830e40c9c1079041c138107041e7041c138107041e41304e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
