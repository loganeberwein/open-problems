import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5465 : run (boxR T) 60 393216 1441792 131072 131072 434176 442368 0x1087041e041c07908243209c1082782090827041e7041c2090827810708421e41070824209e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5466 : run (boxR T) 60 65536 1638400 65536 65536 434176 438272 0x107041e0c1079041c10783041e702409c10781070824209e409027041e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5467 : run (boxR T) 60 65536 1638400 65536 65536 438272 442368 0x1070e041c1079041c38107041e70830e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
