import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p721 : run (boxS T true false) 60 8110080 3014656 147456 131072 0 4096 0x30e030e40c39c0c39030e790c380c39030e7030e40c39e70c380c39030e7030e40c39e430e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p722 : run (boxS T true false) 60 8110080 3014656 147456 131072 4096 8192 0xc39030e7030e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p723 : run (boxS T true false) 60 8331264 2228224 73728 131072 0 4096 0x20c390830e70e0c81070e432041c39c0c39030e790830e420c39c3832041c390c81070e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
