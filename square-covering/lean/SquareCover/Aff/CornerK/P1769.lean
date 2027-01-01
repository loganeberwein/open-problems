import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4684 : run (boxR T) 60 1507328 2031616 65536 65536 352256 360448 0x30e0c10790383041e7041c3830e41070e0c39e04c3832430e0c9c32090879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4685 : run (boxR T) 60 1703936 1179648 131072 131072 352256 360448 0x30e0c10790c383041e7041c20908278209082703830e40e0c39e41070824209e0824209c30e0c3903830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
