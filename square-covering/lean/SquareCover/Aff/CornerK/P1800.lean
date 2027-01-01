import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4764 : run (boxR T) 60 1277952 1376256 32768 65536 364544 368640 0x70209e01c107908430e0c39c2090832782090380e70c380e430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4765 : run (boxR T) 60 1245184 1507328 65536 65536 360448 368640 0x30e090c3830e70c8243041e0c0879e082430e0c079c20c390c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
