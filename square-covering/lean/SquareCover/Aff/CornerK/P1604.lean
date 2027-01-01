import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4256 : run (boxR T) 60 1867776 196608 32768 65536 319488 323584 0x870e041c07908241c2090827830e0c39080e70c8420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4257 : run (boxR T) 60 1933312 196608 32768 65536 319488 323584 0x30e0c90c3830e70420c39e0c8430e0c39c10c383279041c2090782090870c3830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4258 : run (boxR T) 60 1900544 196608 65536 65536 323584 327680 0x930241e0832409c209082790c3810704e701c07808270e41304e024c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
