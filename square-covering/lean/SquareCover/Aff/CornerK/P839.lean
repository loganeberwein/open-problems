import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2235 : run (boxR T) 60 1441792 655360 131072 131072 98304 106496 0xe03903827041c21078107041e43041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2236 : run (boxR T) 60 1376256 917504 65536 131072 98304 106496 0xc38327084301e039e021c07901c209082780c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2237 : run (boxR T) 60 1507328 917504 65536 131072 98304 106496 0x320903830e70430e0c39e030e0c39c0c383279013800e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2238 : run (boxR T) 60 1638400 131072 65536 131072 98304 106496 0xc830e7009e0240930e0c830e4c0903279c0c830e790c809070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
