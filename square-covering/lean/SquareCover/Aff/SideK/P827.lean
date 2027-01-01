import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2386 : run (boxR T) 60 1441792 1703936 131072 131072 122880 131072 0x3041e0390c1380e70138240e09c13204c390827810701380e4209e42090870241e041c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2387 : run (boxR T) 60 1376256 1900544 65536 65536 122880 126976 0x2108704c21087804e43041e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2388 : run (boxR T) 60 1376256 1900544 65536 65536 126976 131072 0x301e0c1390c30e10780e700079c02780079087080701e4209e430e090270c84e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
