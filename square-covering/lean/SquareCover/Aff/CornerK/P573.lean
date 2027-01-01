import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1535 : run (boxS T true true) 60 8404992 4423680 147456 294912 8192 16384 0x1027041e020c39c1080e7908241c107820c39030e700e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1536 : run (boxS T true true) 60 8699904 4423680 147456 294912 8192 16384 0x107041e00c39c030e790841c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1537 : run (boxS T true true) 60 9142272 3833856 294912 294912 8192 16384 0x107041e041c1079041c1078107041e704c138107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
