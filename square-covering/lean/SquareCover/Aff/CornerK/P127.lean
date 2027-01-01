import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p338 : run (boxS T true false) 60 7815168 917504 147456 131072 4096 8192 0x20c3903830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p339 : run (boxS T true false) 60 8110080 655360 147456 131072 0 4096 0x30e030e40c39c0c39030e790c380c39030e7030e40c39e70c380c39030e7030e40c39e430e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p340 : run (boxS T true false) 60 8110080 655360 147456 131072 4096 8192 0xc39030e7030e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
