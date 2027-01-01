import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p87 : run (boxS T true false) 60 3686400 393216 147456 131072 0 8192 0x30e01c390c38070e70c383241e01c107807041e41320824c9c3204c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p88 : run (boxS T true false) 60 3907584 131072 73728 131072 0 4096 0x209082704e0830e4c3901c078030e700c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p89 : run (boxS T true false) 60 4055040 131072 73728 131072 0 4096 0xc380e70c832420c39e00e039c20390c3830e790c3830e4132024c9c320c907830e01c079024c820930e70c840c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
