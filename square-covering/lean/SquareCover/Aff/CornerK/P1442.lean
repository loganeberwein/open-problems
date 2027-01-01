import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3844 : run (boxR T) 60 393216 655360 131072 131072 294912 303104 0x30e0c3908270c824209e0c3824209c2090879082421c10782107041e704209c1078209082701e4210704e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3845 : run (boxR T) 60 393216 917504 131072 131072 294912 303104 0xe0390c83270c841e0c3830e4320c9c10790824320c9c2108782090c3830e70409e7041c381070e41070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
