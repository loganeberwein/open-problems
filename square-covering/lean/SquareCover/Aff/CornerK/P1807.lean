import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4779 : run (boxR T) 60 1376256 1900544 65536 65536 360448 368640 0xe0c10790383041e70c10781070e40702409e041c079e041c10781070e41070841e04c39c30e0c90c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4780 : run (boxR T) 60 1376256 2031616 65536 65536 360448 368640 0xe0c3903830e70c10781070e43041e041c39e01c107830e4107041e041c39c30e0c90c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
