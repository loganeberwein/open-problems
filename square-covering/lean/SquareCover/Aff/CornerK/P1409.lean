import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3763 : run (boxR T) 60 2064384 65536 32768 65536 286720 290816 0x30e0c39070c3830e40e039e0c3830e409c320c90c3830e790c138304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3764 : run (boxR T) 60 1998848 65536 32768 65536 290816 294912 0x30e0c390380e70c8430e0c39e0c3832430e0c39c10c3830e7904c107813080e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3765 : run (boxR T) 60 2064384 65536 32768 65536 290816 294912 0x39070c3830e41e03830e41c30e0c390790c138304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
