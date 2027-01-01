import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2768 : run (boxR T) 60 1507328 917504 65536 131072 155648 163840 0x70e0c107904c2039380e0c390270c07807240e0c039079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2769 : run (boxR T) 60 1835008 262144 262144 262144 155648 163840 0x90270e03241c13b041c090278210827024209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2770 : run (boxR T) 60 1835008 786432 262144 262144 155648 163840 0x2090703830e421e041c0907b0c3830e4039c0701e01c90c1383024e781070824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
