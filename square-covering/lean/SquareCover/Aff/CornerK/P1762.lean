import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4664 : run (boxR T) 60 917504 1966080 131072 131072 352256 360448 0x30e0390c3830e70c3830e407040e039e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4665 : run (boxR T) 60 1179648 1179648 131072 131072 352256 360448 0xe03908270c3830e4209e04209c20908790c8243209c210827821087041e708241c210782090704e4107041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
