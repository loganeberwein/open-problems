import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p465 : run (boxS T true false) 60 7004160 1441792 73728 131072 0 4096 0x10704039e030e40c39c0c39038301e7902430e0c39c30e0c390832780e0c0790c38107041e70c3810704e4321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p466 : run (boxS T true false) 60 6930432 1441792 147456 131072 4096 8192 0x30e0c10790c3810270241e70c3810270241e43204c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p467 : run (boxS T true false) 60 6561792 1703936 73728 131072 0 4096 0xe0c390c830e70c8324e0c3807041e43204c9c3204c9390327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
