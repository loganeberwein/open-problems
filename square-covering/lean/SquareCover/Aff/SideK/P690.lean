import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1990 : run (boxR T) 60 491520 1245184 32768 65536 65536 69632 0x10784041e00879e10041e0102790421c107802409e78040421e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1991 : run (boxR T) 60 425984 1245184 32768 65536 69632 73728 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1992 : run (boxR T) 60 491520 1212416 32768 32768 69632 73728 0x241e0210827904c8024e700724e040421e1c1072084209c390241c820908270e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1993 : run (boxR T) 60 491520 1277952 32768 32768 69632 73728 0x409e10090278021e70810724204c9e01072039041c80870e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
