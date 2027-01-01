import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1912 : run (boxS T true true) 60 8994816 5160960 147456 147456 61440 65536 0x107041e041c1079041c1078107041e7041c1078107041e41070409e041c0908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1913 : run (boxS T true true) 60 9289728 4866048 147456 147456 57344 61440 0x107041e041c10790841c210781070421e7041c1078107041e421080e70840e0c39e040e09c10c38279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
