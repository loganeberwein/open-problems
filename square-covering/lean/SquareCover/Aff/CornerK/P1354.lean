import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3623 : run (boxR T) 60 327680 917504 65536 131072 278528 286720 0x1070e041c139041c078090704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3624 : run (boxR T) 60 458752 917504 65536 131072 278528 286720 0x107204c90c830e708241e0824c820930e430e04c39c2090832790c83241c2090780e0390708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3625 : run (boxR T) 60 655360 131072 131072 131072 278528 286720 0x107041e041c1390c3830e704c38070e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
