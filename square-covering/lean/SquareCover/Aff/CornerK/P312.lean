import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p854 : run (boxS T true false) 60 4939776 3604480 73728 65536 0 4096 0x107042039e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p855 : run (boxS T true false) 60 4866048 3538944 147456 131072 4096 8192 0x301e0c07901c10781080e7080e40c9e7041c107809080e7080e40c9e410704e0324c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p856 : run (boxS T true false) 60 5087232 3211264 73728 65536 0 4096 0x30e0c390c83270c84e041c13820c39027024e41c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
