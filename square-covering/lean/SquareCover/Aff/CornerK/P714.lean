import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1906 : run (boxR T) 60 1638400 655360 65536 131072 65536 73728 0x30e0c901381304e70c3841304e04c139e00701e01c079c01c07830e7904c13813004e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1907 : run (boxR T) 60 1769472 655360 65536 131072 65536 73728 0x701e0c39004e70c3830e404c139e0130e01c079c0c380701e790c38304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1908 : run (boxR T) 60 1703936 917504 131072 131072 65536 73728 0x701e04c13904c138107041e701c0781304e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
