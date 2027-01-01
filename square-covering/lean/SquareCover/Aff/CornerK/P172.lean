import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p458 : run (boxS T true false) 60 6266880 1966080 73728 131072 0 4096 0x30e0c390c83270c84e0c38090704e4c3907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p459 : run (boxS T true false) 60 6414336 1900544 73728 65536 0 4096 0x30e0c390c83270c8324e0c380907041e43204c9c32139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p460 : run (boxS T true false) 60 6414336 2031616 73728 65536 0 4096 0x10827030e430e0c39e030e40e0c0279c30e0c02790c38090704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p461 : run (boxS T true false) 60 6340608 1966080 147456 131072 4096 8192 0x301e01c1027904c38090704e70c38090704e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
