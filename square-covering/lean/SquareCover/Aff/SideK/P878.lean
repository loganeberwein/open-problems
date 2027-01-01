import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2548 : run (boxR T) 60 1572864 524288 524288 524288 204800 212992 0xb02e0c382c30e0c3bb02c0b830e0b0c382ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2549 : run (boxR T) 60 262144 1572864 262144 524288 204800 212992 0x130e04c07b0c830ee0c3830e01c030e7930c07803270e40c38130e4e01380e4c320939ec30e043213021e0c9c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2550 : run (boxR T) 60 786432 1572864 262144 524288 204800 212992 0x30382e0039c0c3830e7803830e7030e0c39ec0c827009e00e4321c30e0c393bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
