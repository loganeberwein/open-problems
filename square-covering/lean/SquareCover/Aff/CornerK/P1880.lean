import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4967 : run (boxR T) 60 1835008 1835008 262144 262144 376832 385024 0x2090270409e041c0907b041c10782090380e708430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4968 : run (boxR T) 60 131072 262144 131072 262144 385024 393216 0x13041e0c3903827041c0780701e4304e04c1079e0c3830e4320c9c320c90827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4969 : run (boxR T) 60 393216 262144 131072 262144 385024 393216 0x30e0c908270824209e0832430e0c39c0e0901c38070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
