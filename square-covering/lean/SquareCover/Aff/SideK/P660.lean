import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1901 : run (boxS T true true) 60 6782976 9142272 294912 294912 57344 65536 0x24209e02409c01e0c908107279020079038041e782090801e70c8132410721e70840721c841321321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1902 : run (boxS T true true) 60 7667712 5898240 589824 1179648 57344 65536 0x20b0c10780409ee03801ec07024209e0409c20908327bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
