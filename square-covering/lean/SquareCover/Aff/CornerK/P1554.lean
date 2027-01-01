import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4126 : run (boxR T) 60 1736704 65536 32768 65536 311296 315392 0x10701e041c10790c830e409c20c90827830e0c3903830e704320c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4127 : run (boxR T) 60 1802240 65536 32768 65536 311296 315392 0x320c90c3830e702430e0c39e0430e039c10c83279082421c0e0c3907809070c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
