import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p847 : run (boxS T true true) 60 4055040 8626176 73728 73728 16384 20480 0x41c8107241072041c9e002409e400908279c1072041c9041c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p848 : run (boxS T true true) 60 4055040 8773632 73728 73728 16384 20480 0x41c8107241072041c9e000279c1072041c9041c8107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p849 : run (boxS T true true) 60 3981312 8699904 147456 147456 20480 24576 0x10780e4041e039e0201c90810727900e0900782780810724072041c9e7084c841e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
