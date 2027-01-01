import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4639 : run (boxR T) 60 131072 1179648 131072 131072 352256 360448 0x30e0c079041c1082781082704209e7041c107810704e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4640 : run (boxR T) 60 131072 1441792 131072 131072 352256 360448 0x908702421e0841c21079041c138130e7041c1078107041e413041e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4641 : run (boxR T) 60 393216 1179648 131072 131072 352256 360448 0x130e0c390c078301e70c3830e407041e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
