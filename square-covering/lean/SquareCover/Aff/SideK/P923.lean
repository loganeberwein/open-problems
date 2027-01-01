import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2668 : run (boxR T) 60 786432 1835008 262144 262144 385024 393216 0x900e70840e09e00e4039c30e0c90c38327b01c3810870ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2669 : run (boxR T) 60 1572864 1572864 524288 524288 385024 393216 0x230830ee02c20c3bb00ec0e0c3b8301e0cb0c3830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2670 : run (boxR T) 60 262144 262144 262144 262144 393216 401408 0x30e0c3930e001e0079c30e03901c3830e7b004e4209c13041e041c10790804e7830e0c3932e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
