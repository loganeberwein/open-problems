import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4615 : run (boxR T) 60 655360 917504 131072 131072 352256 360448 0x30e0c390c07807041e70c07807041e410704209e04209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4616 : run (boxR T) 60 917504 786432 131072 262144 352256 360448 0x30e0c390c3830e70c3830e430e0c39e0c38301e430e0c39c07041e0209c107904c0907813080e4209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4617 : run (boxR T) 60 1179648 262144 131072 262144 352256 360448 0x10704e04c390c3830e70c3830e4320c9e0c383240870e0c9c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
