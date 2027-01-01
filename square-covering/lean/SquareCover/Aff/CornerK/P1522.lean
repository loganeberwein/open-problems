import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4045 : run (boxR T) 60 327680 1769472 65536 65536 307200 311296 0x107041e041c10790c381304e7041c138107041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4046 : run (boxR T) 60 458752 1638400 65536 65536 303104 307200 0x2090827082409e0209c2090827904c3809070e70c3809304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4047 : run (boxR T) 60 458752 1638400 65536 65536 307200 311296 0x9070e08241c209390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
