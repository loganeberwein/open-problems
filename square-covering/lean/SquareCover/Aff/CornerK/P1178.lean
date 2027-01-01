import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3156 : run (boxR T) 60 196608 917504 65536 131072 229376 237568 0x304e0c3900e70c38324320c39e0c384209c10c3830e7904c090781070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3157 : run (boxR T) 60 393216 655360 131072 131072 229376 237568 0x20930e082409c3903830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3158 : run (boxR T) 60 393216 917504 131072 131072 229376 237568 0x3870c8324209e0c209082790c824209c209382090827082409e70824c0e0393820902708241e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
