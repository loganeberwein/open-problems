import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3766 : run (boxR T) 60 2031616 196608 65536 65536 286720 294912 0x30e0c390430e0c39c10c8327810c3830e701e70c38324070e01c39e0c3830e410c832701e01c39c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3767 : run (boxR T) 60 1966080 393216 131072 131072 286720 294912 0x70e0c39043209c10827810827041e70c38304e40701e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
