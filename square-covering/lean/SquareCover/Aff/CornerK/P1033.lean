import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2761 : run (boxR T) 60 1245184 851968 65536 65536 159744 163840 0xe1038301e4039c3009e021c90c38130e78027210c13830e7030e0c39e70410c3830e7030e0c39e030e0c39c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2762 : run (boxR T) 60 1245184 983040 65536 65536 155648 163840 0x21087041e041c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2763 : run (boxR T) 60 1441792 655360 131072 131072 155648 163840 0xe0c090790383041e7041c0902782039080e7080824e421e4302409e02409c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
