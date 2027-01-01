import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4034 : run (boxR T) 60 65536 1769472 65536 65536 303104 307200 0x30e0c390c3830e70c0783041e4070824209e04209c209080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4035 : run (boxR T) 60 65536 1769472 65536 65536 307200 311296 0x30e0c3901c1078301e70c078301e4107042039e041c1038279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4036 : run (boxR T) 60 196608 1638400 65536 65536 303104 311296 0x30e0c3908270c3830e40e0c39e0c3830e40e0c39c30e0c390c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
