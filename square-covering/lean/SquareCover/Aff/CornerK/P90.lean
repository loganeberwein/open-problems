import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p244 : run (boxS T true false) 60 4497408 4128768 73728 65536 0 4096 0x107041e0c381304e430e0c39c30e04c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p245 : run (boxS T true false) 60 4644864 4063232 73728 131072 0 4096 0x107041e0c381304e430e0c39c30e04c1390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p246 : run (boxS T true false) 60 4571136 4063232 147456 131072 4096 8192 0x30e0c390c3830e70c3830e407041e009c09080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p247 : run (boxS T true false) 60 294912 3407872 294912 262144 8192 16384 0x10704e082409c2139070c830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
