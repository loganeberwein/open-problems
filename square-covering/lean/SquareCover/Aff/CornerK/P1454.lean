import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3876 : run (boxR T) 60 1769472 196608 65536 65536 294912 303104 0x210c827084209e04209c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3877 : run (boxR T) 60 1703936 393216 131072 131072 294912 303104 0x30e0c39041c10780701e7041c0e0903827813041e410708421e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3878 : run (boxR T) 60 1867776 65536 32768 65536 294912 299008 0x701e01c390c3830e409c320c903830e7830e0c39080e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
