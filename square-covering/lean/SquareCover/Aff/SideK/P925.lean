import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2673 : run (boxR T) 60 786432 524288 262144 524288 393216 401408 0x30241e01c13b0383240e0c9c21082782090704ee0c380c0783270421ec1082708242039e0824209c32107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2674 : run (boxR T) 60 1572864 524288 524288 524288 393216 401408 0x10701e084c13b0810701ee08c04e3b080870ec20c3b820907084209e0093b0209c82090270c832430e0c39eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2675 : run (boxR T) 60 262144 1572864 262144 524288 393216 401408 0x320cb02e0c830ec20c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
