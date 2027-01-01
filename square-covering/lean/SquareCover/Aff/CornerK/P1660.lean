import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4393 : run (boxR T) 60 720896 1703936 65536 131072 327680 335872 0x210708430e039e041c10382790380e430e0c39c30e0c390327810c380e70c3830e4320c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4394 : run (boxR T) 60 589824 1900544 65536 65536 327680 335872 0x30e039007801e7021c20908278301e410704e041c1079e0824209c01e03901c107807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
