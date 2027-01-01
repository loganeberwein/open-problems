import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p991 : run (boxS T true false) 60 8404992 3801088 147456 131072 4096 8192 0x3041e0c10790c10783041e70c381070e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p992 : run (boxS T true false) 60 8331264 4063232 73728 131072 0 4096 0x30e0c390830e704e04c3820c39070e432041c39c30e0c39030e790830e420c39c3832041c390c81070e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
