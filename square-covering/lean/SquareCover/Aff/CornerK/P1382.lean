import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3693 : run (boxR T) 60 294912 1769472 32768 65536 282624 286720 0x10380e70c3830e420c9e040e1c0e0390c832790c8324209c107832039082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3694 : run (boxR T) 60 360448 1769472 32768 65536 282624 286720 0x301e0c3901c0e10c380e783040e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3695 : run (boxR T) 60 458752 1638400 65536 65536 278528 286720 0xe090380e70c07830e403870380e430e0c39e0c0e10c38279e08240e09c30e0390c0827830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
