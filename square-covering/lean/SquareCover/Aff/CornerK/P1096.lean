import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2939 : run (boxR T) 60 327680 655360 65536 131072 188416 196608 0x209030e7082409e0830e421c20c39082790c3841c30e10781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2940 : run (boxR T) 60 458752 655360 65536 131072 188416 196608 0x2090830e708240c39e0830e430e1c20c3908790c382421c30e090781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2941 : run (boxR T) 60 393216 917504 131072 131072 188416 196608 0x1070e0c90430e0c39c0c8780701e708430e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
