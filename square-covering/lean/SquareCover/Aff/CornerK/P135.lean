import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p358 : run (boxS T true false) 60 8404992 655360 147456 131072 4096 8192 0x30e0c10790c383041e70c38090270e430e02409c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p359 : run (boxS T true false) 60 8331264 917504 73728 131072 0 4096 0xe0c390c3830e70e0c81070e432041c39c0c39030e790c3830e430e0c39c3832041c390c81070e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
