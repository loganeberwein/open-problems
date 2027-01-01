import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2866 : run (boxR T) 60 1245184 917504 65536 131072 172032 180224 0x90c38270430e09e0c84209c210c87904c13813080e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2867 : run (boxR T) 60 1441792 655360 131072 131072 172032 180224 0x30e09070c8241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2868 : run (boxR T) 60 1376256 917504 65536 131072 172032 180224 0x20c3901c07830e708324070e09e0c3824209c30e108790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2869 : run (boxR T) 60 1507328 917504 65536 131072 172032 180224 0xc390c382708301e4301e039e0c382409c30e0c908279041c2090781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
