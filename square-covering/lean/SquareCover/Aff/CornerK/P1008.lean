import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2695 : run (boxR T) 60 1245184 655360 65536 131072 147456 155648 0x30e0c3930c38324e0c3841c07930c84c0780701e40c39e01c0278082701e40e0c39c07210c3830e790c827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2696 : run (boxR T) 60 1179648 917504 131072 131072 147456 155648 0x320c90c8327041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2697 : run (boxR T) 60 1376256 589824 65536 65536 147456 155648 0x32090704e041c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2698 : run (boxR T) 60 1376256 720896 65536 65536 147456 151552 0x30e0c3930c3830e41e0c3830e41c30e1079070c383241c3210780270209e4039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
