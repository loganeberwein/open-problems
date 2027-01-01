import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p650 : run (boxS T true false) 60 6266880 2293760 73728 65536 0 4096 0x1070421e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p651 : run (boxS T true false) 60 6414336 2228224 73728 131072 0 4096 0x107041e030e40c39c0e0c3903830e79041c10780c39030e703830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p652 : run (boxS T true false) 60 6340608 2228224 147456 131072 4096 8192 0x30e0c390c38301e70c38301e430e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
