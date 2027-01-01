import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2011 : run (boxR T) 60 1900544 917504 65536 131072 73728 81920 0x30e01c0790c3841304e01c079c0c380701e7801c3830e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2012 : run (boxR T) 60 2031616 917504 65536 131072 73728 81920 0x30e01c07901c3830e404c139c30e0c904c138130e7801c0780701e700701e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2013 : run (boxR T) 60 131072 1179648 131072 131072 73728 81920 0x10701e041c107904c138107041e7041c10781070841e40930824e04039c1030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
