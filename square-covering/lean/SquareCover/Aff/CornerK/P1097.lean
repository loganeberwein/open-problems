import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2942 : run (boxR T) 60 655360 131072 131072 131072 188416 196608 0x3041e041c10790c10781027041e70421c3830e4210870e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2943 : run (boxR T) 60 655360 393216 131072 131072 188416 196608 0x107082409e080e4209c2107904c10780907041e708421c138130e41070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2944 : run (boxR T) 60 917504 131072 131072 131072 188416 196608 0x82421e01079041c10783041e70824c3820930e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
