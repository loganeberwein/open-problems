import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2637 : run (boxR T) 60 786432 524288 262144 524288 352256 360448 0x30e0c107b080827082430e0c9ee03830ec203930c81324e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2638 : run (boxR T) 60 1572864 524288 524288 524288 352256 360448 0x1cb0c0907804ee0c20902782c2107009e04c13bb08421c13821070ec30e0b830e0824209c0827b080872ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
