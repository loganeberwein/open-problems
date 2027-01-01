import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1988 : run (boxR T) 60 1507328 393216 65536 131072 73728 81920 0x304e0c1390c3830e4c30e0c390c3830e783210c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1989 : run (boxR T) 60 1114112 589824 65536 65536 73728 81920 0x20908270c8041e4201079e0841c0e039038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1990 : run (boxR T) 60 1114112 720896 65536 65536 73728 81920 0x2090c3830e701c107801e40e090703241e0c209079e0430e0c9c210108783279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1991 : run (boxR T) 60 1245184 589824 65536 65536 73728 81920 0x107041e04c80241e4321c09079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
