import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2816 : run (boxR T) 60 1245184 851968 65536 65536 163840 167936 0x3009e021c90c1380930830e4e70c84203930c38301e4039e0c078027021e40e0c39c3210c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2817 : run (boxR T) 60 1245184 851968 65536 65536 167936 172032 0xe0c39304c078027021e40e0c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2818 : run (boxR T) 60 1245184 983040 65536 65536 163840 172032 0x3041e0409c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
