import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4734 : run (boxR T) 60 131072 1179648 131072 131072 360448 368640 0x107041e04c3901c078107041e7041c2107807041e410704e0421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4735 : run (boxR T) 60 131072 1441792 131072 131072 360448 368640 0x107041e0409c10790421c107821070841e701c38107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4736 : run (boxR T) 60 393216 1179648 131072 131072 360448 368640 0x2107041e04c1390c3830e7041c10781304e4301e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
