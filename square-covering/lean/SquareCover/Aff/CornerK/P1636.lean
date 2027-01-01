import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4333 : run (boxR T) 60 327680 917504 65536 131072 327680 335872 0x30e0c390c83270c8421e0c3830e43209c10790824209c10782090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4334 : run (boxR T) 60 458752 851968 65536 65536 327680 335872 0x30e0c3901c10780704e70c38070e430e0c39e0c3830e40704e041c139c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4335 : run (boxR T) 60 458752 983040 65536 65536 327680 335872 0x20903830e7080e430e0c39e082430e0c39c0e0390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
