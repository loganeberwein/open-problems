import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4070 : run (boxR T) 60 1179648 1835008 131072 262144 303104 311296 0x30e0c90c3830e70c10780e4107041e0c1079e01c1078301e40907024e0209c1079c30e0c13904c13810701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4071 : run (boxR T) 60 1376256 1703936 65536 131072 303104 311296 0x108701e041c39083241c09078108270421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
