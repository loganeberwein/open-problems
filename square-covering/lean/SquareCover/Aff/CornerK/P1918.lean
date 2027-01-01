import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5070 : run (boxR T) 60 1179648 131072 131072 131072 393216 401408 0x20930824209e0824209c21082790c38304e70209c380870e413041e041c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5071 : run (boxR T) 60 1179648 393216 131072 131072 393216 401408 0x30e0c39030e0c9c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5072 : run (boxR T) 60 1441792 131072 131072 131072 393216 401408 0x30e0c3908270c093830824e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
