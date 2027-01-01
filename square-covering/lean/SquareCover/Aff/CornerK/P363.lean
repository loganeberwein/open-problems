import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p993 : run (boxS T true false) 60 8478720 4063232 73728 131072 0 4096 0x30e0c39070c3830e41e0c381304e40c39c30e04c13903830e79041c10780c39030e703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p994 : run (boxS T true false) 60 8404992 4063232 147456 131072 4096 8192 0x70209e030e0c39c0c3830e790c2090783041e70209c08780c3830e70e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
