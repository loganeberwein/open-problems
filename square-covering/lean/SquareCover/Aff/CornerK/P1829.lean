import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4836 : run (boxR T) 60 655360 1703936 131072 131072 368640 376832 0x30e0c390c3810701e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4837 : run (boxR T) 60 655360 1966080 131072 131072 368640 376832 0x130e041c13908327083241e01c13807041e4320c39c3204c39027904c13810704e7041c138090704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
