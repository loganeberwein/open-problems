import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5229 : run (boxR T) 60 1769472 917504 65536 131072 409600 417792 0x101c87041e041c10790c107810701e40e0139c07209041c107810701e7810701e01c904c1078107041e70410701e01c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5230 : run (boxR T) 60 1966080 655360 131072 131072 409600 417792 0x30e01c1079041c1078090827024209e704c107810708241e4107041e024209c0908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
