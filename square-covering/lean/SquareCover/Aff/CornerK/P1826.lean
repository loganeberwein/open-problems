import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4828 : run (boxR T) 60 393216 1835008 131072 262144 368640 376832 0x30e0c390c3830e70830e420c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4829 : run (boxR T) 60 589824 1179648 65536 131072 368640 376832 0x2090c3830e7082430e0c39e0c3830e421c30e0c3908790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4830 : run (boxR T) 60 720896 1179648 65536 131072 368640 376832 0x2090c380701e7082430e0c39e01c38130e4321c30e0c39087904c1383241c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
