import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2540 : run (boxR T) 60 1179648 655360 131072 131072 131072 139264 0xc8720390c3830e4c30e0c393830e0c39070c383241e7032430e0c39070c383241e0c841c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2541 : run (boxR T) 60 1179648 917504 131072 131072 131072 139264 0x1e10380e7041c138107041e43204c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2542 : run (boxR T) 60 1376256 655360 65536 131072 131072 139264 0x4c3830e7030e0c9e0321c9024c20c393830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
