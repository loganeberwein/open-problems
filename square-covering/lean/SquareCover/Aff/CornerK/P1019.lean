import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2724 : run (boxR T) 60 1245184 1441792 65536 131072 147456 155648 0x10c380701e70430e01c079e0c3830e421c30e0c39087904c1382421c1304e090878107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2725 : run (boxR T) 60 1376256 1114112 65536 65536 147456 155648 0x3210c87041e041c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2726 : run (boxR T) 60 1376256 1245184 65536 65536 147456 151552 0x30e0c3930c38240c39e0c840e0c39c10c3830e79308430e0c39c0c3832780c382701e4003939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
