import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3050 : run (boxR T) 60 655360 1179648 131072 131072 204800 212992 0xe0c093901c38301e708241c20908278209070380e42039e410270824209e04209c209083279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3051 : run (boxR T) 60 655360 1441792 131072 131072 204800 212992 0xe0c90421c0780701e703830e40701e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3052 : run (boxR T) 60 917504 1310720 131072 262144 204800 212992 0x20c3903830e70c8243082409e0824c20908279e08243041e041c079c0e0c901c0780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
