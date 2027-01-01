import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3015 : run (boxR T) 60 1310720 1572864 262144 524288 196608 204800 0x2090827024e0241c07b0c3830ee041c0938209303830e40e0c39ec20390703830e4039e0c8430e0c39c090c10780701e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3016 : run (boxR T) 60 1835008 1572864 262144 524288 196608 204800 0x70421e08241c2093b024c2108278108270824209ee0824209c10878304ec1080e702420c9e00e41c2093bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
