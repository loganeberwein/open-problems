import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p487 : run (boxS T true false) 60 4792320 3014656 73728 131072 57344 61440 0x301e0c1390c3830e70c38130e43209e0c3830e4320c9c30e0c39079041c138130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p488 : run (boxS T true false) 60 4939776 3014656 73728 131072 57344 61440 0x30e0c390c3830e70c3830e430e0c39e0c380e40e09c30e0c390c3830e790382421c30e0c907810708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
