import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2976 : run (boxR T) 60 1835008 1572864 262144 524288 188416 196608 0x3041e0841c20390827b082409c3810827084209ee04209c1078093041ec1087082409e03830e41c20c390327bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2977 : run (boxR T) 60 131072 262144 131072 262144 196608 204800 0x20c39070830e41e04c1390c3827030e41c0c9078130e43209e0841c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2978 : run (boxR T) 60 393216 131072 131072 131072 196608 204800 0x902701e0c902409c10781070e70c8243209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
