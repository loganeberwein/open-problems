import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2790 : run (boxR T) 60 1507328 1179648 65536 131072 155648 163840 0x30e130c84e0c10790c383041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2791 : run (boxR T) 60 1376256 1376256 65536 65536 155648 163840 0x3210c3830e7040701e01c03830e79e0301e4301e01c038301e79c20c3900e0c39c0c078070e780c3830e7030e1e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2792 : run (boxR T) 60 1376256 1507328 65536 65536 155648 163840 0x1302409e02409c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
