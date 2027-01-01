import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3186 : run (boxR T) 60 65536 1638400 65536 65536 229376 237568 0x30e0c390c381070e70c830e40c9e0c3830e430e0c39c30e0c390c38070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3187 : run (boxR T) 60 65536 1769472 65536 65536 229376 237568 0x1038270c80e4320c9e08240e039c20c90383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3188 : run (boxR T) 60 196608 1703936 65536 131072 229376 237568 0x20908270409e082421c10790421c2090107830e783040e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
