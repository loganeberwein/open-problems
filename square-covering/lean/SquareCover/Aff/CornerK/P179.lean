import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p480 : run (boxS T true false) 60 7151616 1179648 73728 131072 0 4096 0x903830e70c3830e420c9e03830e430e01c1079c30e01c10790c8132790830e4c83204c9327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p481 : run (boxS T true false) 60 7299072 1179648 73728 131072 0 4096 0x3009e030e40c39c0c3903830e790240e039c0e0390830e780c390c3807041e70c3807041e430e04c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
