import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3533 : run (boxR T) 60 720896 589824 65536 65536 270336 278528 0x30e0c390c82708241e0c80724209c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3534 : run (boxR T) 60 720896 720896 65536 65536 270336 278528 0x2103830e70c13810704e413204c9e04c3810701e43041e0c1079c107024e041c2093904c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
