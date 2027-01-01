import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2989 : run (boxR T) 60 851968 458752 65536 65536 196608 204800 0x20c3900e09082780841e7009c820390c38270e43209320824c9e04041e039c2090870824e041c2139084c813279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2990 : run (boxR T) 60 983040 393216 65536 131072 196608 204800 0x1300e41e0c390c10380e7800e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
