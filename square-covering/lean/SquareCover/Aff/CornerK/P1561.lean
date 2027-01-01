import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4144 : run (boxR T) 60 2031616 327680 65536 65536 315392 319488 0x70e01c390c3832430e0c39c10c3830e78210c3830e704320c9e70c3830e40c8701e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4145 : run (boxR T) 60 2031616 458752 65536 65536 311296 319488 0x30e090c83270c38240e09e084209c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4146 : run (boxR T) 60 1638400 655360 65536 131072 311296 319488 0x130e0832409c10790c38090270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
