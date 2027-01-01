import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4900 : run (boxR T) 60 1376256 917504 65536 131072 376832 385024 0x20c390c8270830e4209e0824209c209079084c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4901 : run (boxR T) 60 1507328 917504 65536 131072 376832 385024 0x30e0c390380e70830e430e0c39e0c3830e421c30e0c90827904c2138130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4902 : run (boxR T) 60 1703936 131072 131072 131072 376832 385024 0xe03908270c3830e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
