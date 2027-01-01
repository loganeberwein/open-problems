import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4825 : run (boxR T) 60 458752 1179648 65536 131072 368640 376832 0x2090830e7082420c39e0c3830e421c30e0c3908790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4826 : run (boxR T) 60 393216 1441792 131072 131072 368640 376832 0x30e041c10790409c10278090830e70420c39e70c3810701e410701e0409c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4827 : run (boxR T) 60 131072 1835008 131072 262144 368640 376832 0x20c9083270824209e0c3830e430e0c39c20c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
