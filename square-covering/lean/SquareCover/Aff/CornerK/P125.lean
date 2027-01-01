import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p332 : run (boxS T true false) 60 8183808 393216 73728 131072 0 4096 0x30e030e40c39c0c39030e790c00e780c39030e7030e40e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p333 : run (boxS T true false) 60 8110080 393216 147456 131072 4096 8192 0xc390c3830e70c383009e430e01c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p334 : run (boxS T true false) 60 7741440 655360 73728 131072 0 4096 0x27024320c39e030e40e0c39c0e0c390c3807041e790830e420c39c20c93830e01c10790c813270c81324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
