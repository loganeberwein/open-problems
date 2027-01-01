import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p135 : run (boxS T true false) 60 4313088 3866624 36864 65536 16384 18432 0x1c38070e70320c9e0032701e410704e041c139c01c390c8790c83241c1078210704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p136 : run (boxS T true false) 60 4386816 3833856 36864 32768 16384 18432 0x107041e041c1079041c13810704e7041c13810704e43209e041c1078107041e41304e04c39c10704e04c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
