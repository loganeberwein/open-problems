import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4356 : run (boxR T) 60 1179648 262144 131072 262144 327680 335872 0x20908270380e40e039e0824320c9c2039080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4357 : run (boxR T) 60 1441792 262144 131072 262144 327680 335872 0x30e0c390c383270c3824209e0c3830e410827021e0430e0c9c079c320c90c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4358 : run (boxR T) 60 1179648 786432 131072 262144 327680 335872 0x30e0c390c3830e70c3830e40e039e0c832432039c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
