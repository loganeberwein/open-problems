import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p36 : run (boxS T false false) 60 786432 1572864 262144 524288 24576 32768 0x20908270c3830e430e0c39e0824209c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p37 : run (boxS T false false) 60 524288 1572864 524288 524288 32768 40960 0xe0390380e70c83041e4320c1079e0380e40e039c320c10790c83041e7b2 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p38 : run (boxS T false false) 60 524288 1572864 524288 524288 40960 49152 0x30e0c390c3830e7010724041c9e0c3830e430e0c39c041c9010727b2 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
