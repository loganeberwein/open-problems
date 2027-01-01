import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p468 : run (boxS T true false) 60 6709248 1638400 73728 65536 0 4096 0xe0390c830e70c830e4e0c380270241e430e041c139c30e04c939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p469 : run (boxS T true false) 60 6709248 1769472 73728 65536 0 4096 0x1080e7080e40e039e030e40c39c0e0c390c380270241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p470 : run (boxS T true false) 60 6635520 1703936 147456 131072 4096 8192 0x301e01c102790c380907041e704c38090704e4321e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
