import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3755 : run (boxR T) 60 1638400 131072 65536 131072 286720 294912 0x7041e01c39084320c9c108278108270421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3756 : run (boxR T) 60 1769472 131072 65536 131072 286720 294912 0x10827041e041c0790c383240c8701e01c39c2090c3830e7832090c3830e7082430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3757 : run (boxR T) 60 1703936 393216 131072 131072 286720 294912 0x1304e041c10790c3830e7041c10780701e4304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
