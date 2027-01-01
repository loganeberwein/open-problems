import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p651 : run (boxS T true false) 60 5455872 3276800 147456 131072 32768 40960 0x30e0c390c380e70c138304e430e0c39e0c3830e40e0c39c304e04c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p652 : run (boxS T true false) 60 5455872 3538944 147456 131072 32768 40960 0xc3830e7013041e041c1079e0c078107041e4304e0c139c0701e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
