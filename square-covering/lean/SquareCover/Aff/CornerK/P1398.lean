import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3736 : run (boxR T) 60 851968 393216 65536 131072 286720 294912 0xe0390c3830e70c3830e430e0c9e0380e430e0c39c30e0c390c832790c3830e4209c20908278320c908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3737 : run (boxR T) 60 983040 393216 65536 131072 286720 294912 0x1070824209e041c210827904209c0e0390c3830e78108270380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
