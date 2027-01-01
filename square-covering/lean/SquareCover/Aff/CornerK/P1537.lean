import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4082 : run (boxR T) 60 1769472 1703936 65536 131072 303104 311296 0x2101c827038243021e039e0421c108790c3830e409c304e0c390382782090c3830e7082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4083 : run (boxR T) 60 1638400 1900544 65536 65536 303104 311296 0x320c39082702409e0382421c320c1390c80e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4084 : run (boxR T) 60 1638400 2031616 65536 65536 303104 311296 0x30e0c10790c830e70832420c9e0c380e40e09c09070e0c107904c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
