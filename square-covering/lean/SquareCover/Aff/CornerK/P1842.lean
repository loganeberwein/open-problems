import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4870 : run (boxR T) 60 1245184 1900544 65536 65536 368640 376832 0x20c3903830e70c1078107041e43041e041c10879e0c1078107041e43041e041c1079c1070e0c3908421c107830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4871 : run (boxR T) 60 1245184 2031616 65536 65536 368640 376832 0x2039080e70c383041e4301e041c1079e0c0781070e43041e041c1079c1070e0c39041c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
