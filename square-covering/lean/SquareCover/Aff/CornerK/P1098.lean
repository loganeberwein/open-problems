import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2945 : run (boxR T) 60 917504 393216 131072 131072 188416 196608 0x2039080e700e039c304e0c390c83278108270c380e4209e40e0908270e0824209c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2946 : run (boxR T) 60 589824 655360 65536 131072 188416 196608 0x30e0c390c3830e70c82420c39e0c80701e4130e09c20c390c3827904c0387830e4209c30e09087810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
