import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2539 : run (boxR T) 60 786432 786432 262144 262144 196608 204800 0x203930c381301e4e01c07b04c0278027021e40e04c0939c0872104c0907820390270c383240e1e780701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2540 : run (boxR T) 60 1572864 524288 524288 524288 196608 204800 0x2009c027b00701ee0c380ec30e0c3bb00701ec024e01c07b830e0b0c382ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
