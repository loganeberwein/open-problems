import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5202 : run (boxR T) 60 655360 393216 131072 131072 409600 417792 0x30e0c107904c13830e70c0781300e40e1e4304209e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5203 : run (boxR T) 60 917504 131072 131072 131072 409600 417792 0x270e0209c3904c2090781070824209e704c107830e4080e70321e00e09c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5204 : run (boxR T) 60 917504 393216 131072 131072 409600 417792 0x70e01c390241c10781301e70c3830e410704e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
