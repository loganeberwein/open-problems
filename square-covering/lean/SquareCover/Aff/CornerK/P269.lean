import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p724 : run (boxS T true false) 60 8478720 2228224 73728 131072 0 4096 0x107041e030e40c39c0e0c3903830e79041c10780c39030e703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p725 : run (boxS T true false) 60 8404992 2228224 147456 131072 4096 8192 0x3041e0c10790c10783041e70c381070e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p726 : run (boxS T true false) 60 8331264 2490368 73728 131072 0 4096 0x20c390830e70e0c81070e432041c39c0c39030e790830e420c39c3832041c390c81070e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
