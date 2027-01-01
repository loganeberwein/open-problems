import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p528 : run (boxS T true false) 60 5234688 3276800 73728 131072 16384 20480 0x107030e4039e0c3830e40e0c39c30e0c390c3830e79041c107820c39030e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p529 : run (boxS T true false) 60 5160960 3276800 147456 131072 20480 24576 0x107041e041c1079041c1078107041e7041c107810700e4039e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
