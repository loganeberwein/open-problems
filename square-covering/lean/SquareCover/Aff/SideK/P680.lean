import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1961 : run (boxR T) 60 1212416 589824 32768 65536 65536 69632 0x301e0c0790830e7041c108780701e430e0c39e0c38241304e0c39c30e0904c13830e790c381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1962 : run (boxR T) 60 1277952 589824 32768 65536 65536 69632 0x30e0c39070c3830e409e08420c39c210c3830e790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
