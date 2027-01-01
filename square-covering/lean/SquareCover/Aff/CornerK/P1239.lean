import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3312 : run (boxR T) 60 458752 1376256 65536 65536 245760 249856 0x2090824c209082781308421e701c07801e41032704e00e09c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3313 : run (boxR T) 60 458752 1376256 65536 65536 249856 253952 0x270e021c390241c383210702409e7038304e43041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3314 : run (boxR T) 60 458752 1507328 65536 65536 245760 253952 0x2090c3830e70c380e430e0c39e041c09038279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
