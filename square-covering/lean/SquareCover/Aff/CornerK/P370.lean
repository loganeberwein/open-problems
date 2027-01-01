import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1016 : run (boxS T true false) 60 8921088 4063232 73728 131072 0 4096 0x30e0c39070c3830e41e0c381304e40c39c30e04c139030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1017 : run (boxS T true false) 60 9068544 4063232 73728 131072 0 4096 0x30e0c39070c3830e41e0c381304e40c39c30e04c139030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
