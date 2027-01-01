import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4415 : run (boxR T) 60 1900544 1703936 65536 131072 327680 335872 0x209038270824209e04209c10790c8243209c10782090870e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4416 : run (boxR T) 60 2031616 1638400 65536 65536 327680 335872 0x2039038304e70c38324070e021c39e009c38072413084e0c39c20901c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4417 : run (boxR T) 60 2031616 1769472 65536 65536 327680 335872 0x2039080e70c3832430e0c9e0c3832430e0c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
