import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p938 : run (boxS T true true) 60 2949120 8257536 589824 1179648 57344 65536 0x107041e04c13b0240e039c20908278209070841ee0c8009ec0907202409cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p939 : run (boxS T true true) 60 4128768 7667712 589824 589824 57344 65536 0x30e3009c20902782090827082421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p940 : run (boxS T true true) 60 3833856 8552448 294912 294912 57344 65536 0x107004e4209c20907804e01390827084e4130e04c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p941 : run (boxS T true true) 60 3833856 9142272 294912 294912 57344 65536 0x107020c90c82780824209e40c8243209e001e401e01079c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
