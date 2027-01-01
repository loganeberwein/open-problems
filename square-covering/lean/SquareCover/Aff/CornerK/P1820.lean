import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4811 : run (boxR T) 60 1703936 131072 131072 131072 368640 376832 0x30e0c390830e70c38304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4812 : run (boxR T) 60 1638400 393216 65536 131072 368640 376832 0x10c38327041e04321c390c3830e41c30e0c390827830e0c390270c83240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4813 : run (boxR T) 60 1769472 393216 65536 131072 368640 376832 0x1304e04c139080e701c078072430e0c39e04c38301e40e0c39c10c3830e7904c138130380e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
