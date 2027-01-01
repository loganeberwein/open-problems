import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2729 : run (boxR T) 60 1507328 1245184 65536 65536 147456 155648 0x90270801304e41e420c1079e038013930c13830e4e40e041c39c04e04c3930c3830e4e0c3830e4c30e0c9390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2730 : run (boxR T) 60 1376256 1376256 65536 65536 147456 155648 0x130e0900e0c39c0c3830e780c383272704c138240c8721e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2731 : run (boxR T) 60 1376256 1507328 65536 65536 147456 155648 0x3210c80701e70430e01c079e0c3830e421c30e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
