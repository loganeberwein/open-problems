import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2602 : run (boxR T) 60 524288 524288 524288 524288 286720 294912 0xe03b0c20907830ee038070ec03bb0824c380ec204c3b8320b08ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2603 : run (boxR T) 60 1572864 524288 524288 524288 286720 294912 0x20b0c3830ee081301ec30e01cbb0c3830ec320c3b8301e0c13b01c38130eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2604 : run (boxR T) 60 524288 1572864 524288 524288 286720 294912 0x23082e080ec01e01c3bb0380701ec30e021c107b807024209e04209c0e093b0824209c3830eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
