import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4686 : run (boxR T) 60 1638400 1441792 65536 131072 352256 360448 0x908700e421e08409c2039080e7908241c090827809082703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4687 : run (boxR T) 60 1769472 1441792 65536 131072 352256 360448 0x320c390c3830e70832430e0c9e0824209c210790241c2090782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4688 : run (boxR T) 60 1966080 1179648 131072 131072 352256 360448 0x30e0908270c380e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
