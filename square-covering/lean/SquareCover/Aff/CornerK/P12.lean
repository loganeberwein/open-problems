import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p31 : run (boxS T false false) 60 262144 1835008 262144 262144 8192 16384 0x30824209e0c10790c209082783041e70c8324320c9c830e0c390c3830e724320c90c832720c3830e430e0c39c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p32 : run (boxS T false false) 60 786432 1572864 262144 524288 8192 16384 0x1070380e40e039e041c0e0390380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
