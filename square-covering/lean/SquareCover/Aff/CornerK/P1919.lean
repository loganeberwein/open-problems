import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5073 : run (boxR T) 60 1376256 393216 65536 131072 393216 401408 0x10c8327041e041c390c3830e409c320c90c3830e7830e0c390380e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5074 : run (boxR T) 60 1507328 393216 65536 131072 393216 401408 0x13041e041c0790380e701c84304e04c39e041c078072430e0c139c104c383279041c203907809070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
