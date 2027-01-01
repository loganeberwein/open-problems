import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4378 : run (boxR T) 60 196608 1900544 65536 65536 327680 335872 0x320c39082708324209e0c3830e420c39c30e0c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4379 : run (boxR T) 60 196608 2031616 65536 65536 327680 335872 0x30e0c390c3830e70c3832430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4380 : run (boxR T) 60 327680 1703936 65536 131072 327680 335872 0x20908270824209e0824209c2090827908241c10782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
