import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p236 : run (boxS T true false) 60 4349952 4128768 73728 65536 0 4096 0x10380e70380e40e0c39e0c381304e430e0c39c30e04c13901c1078080e7080e420c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p237 : run (boxS T true false) 60 4276224 4063232 147456 131072 4096 8192 0x80e70320c39e00e039c0c3830e79041c1027820390830e70830e421e701c0878083270e409321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p238 : run (boxS T true false) 60 4497408 3735552 73728 65536 0 4096 0x320c93204c9 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
