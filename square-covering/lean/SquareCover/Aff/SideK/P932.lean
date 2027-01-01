import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2691 : run (boxR T) 60 131072 917504 131072 131072 409600 417792 0x10c8327040827082430e0c39e0209c209038279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2692 : run (boxR T) 60 393216 786432 131072 262144 409600 417792 0xe0c39080e70c832430e0c39e02409c20390c0783041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2693 : run (boxR T) 60 786432 524288 262144 524288 409600 417792 0xb0c2090780ee04c0878320c90c10783041e7040827021e0209c9ec070209e080e40e039c0e0390082780209e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
