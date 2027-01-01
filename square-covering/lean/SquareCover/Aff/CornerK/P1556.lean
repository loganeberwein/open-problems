import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4130 : run (boxR T) 60 1638400 393216 65536 131072 311296 319488 0x70e02409c39041c078090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4131 : run (boxR T) 60 1769472 393216 65536 131072 311296 319488 0x20c908327041e0c380e430e039c20c390830e7908324320c39c090827830e0390c3830e708324320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4132 : run (boxR T) 60 1900544 65536 65536 65536 311296 315392 0x13041e041c090790c3830e708241c30e0c39080e782039070c3830e4209e413041e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
