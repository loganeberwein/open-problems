import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2715 : run (boxR T) 60 917504 1179648 131072 131072 147456 155648 0x10c38327021e021c39030e4c30e0c393830e0c3930c38324e70c3832430e0c93084039e084039c10c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2716 : run (boxR T) 60 851968 1441792 65536 131072 147456 155648 0x10830e70420c39e0830e421c20c390790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2717 : run (boxR T) 60 983040 1441792 65536 131072 147456 155648 0x1080701e704201c39e0c3830e421c20c39087908241c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
