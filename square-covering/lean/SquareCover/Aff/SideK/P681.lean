import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1963 : run (boxR T) 60 1212416 589824 32768 65536 69632 73728 0x1320c0907907024e04c09381304e41c20390270e084c0721087904c8041e79041c830841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1964 : run (boxR T) 60 1277952 589824 32768 65536 69632 73728 0x93080e4e038304e4c30e04c139079080e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1965 : run (boxR T) 60 1245184 720896 65536 65536 65536 69632 0xe09021c108780701e70c382410870430e09e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
