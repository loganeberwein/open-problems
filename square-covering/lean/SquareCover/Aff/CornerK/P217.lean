import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p583 : run (boxS T true false) 60 9289728 1703936 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p584 : run (boxS T true false) 60 9289728 1966080 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p585 : run (boxS T true false) 60 5308416 1572864 589824 524288 16384 24576 0x10704e0c3b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p586 : run (boxS T true false) 60 6193152 1572864 294912 524288 16384 24576 0x1301e0241c1027904c380930e704c38093241e041c13b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
