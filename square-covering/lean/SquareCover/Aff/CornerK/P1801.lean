import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4766 : run (boxR T) 60 1376256 1114112 65536 65536 360448 368640 0x30e0c3903830e70c1078107041e43041e041c1079e0c107810701e43041e041c1079c1070e0c39041c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4767 : run (boxR T) 60 1376256 1245184 65536 65536 360448 364544 0x3041e041c390c10781070e701c07830e41070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
