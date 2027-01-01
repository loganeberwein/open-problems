import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4265 : run (boxR T) 60 2064384 327680 32768 65536 323584 327680 0x321080e70420c9e0430e0c39c0790241c20390782090703830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4266 : run (boxR T) 60 2031616 458752 65536 65536 319488 327680 0x1070421e0c1079041c210783041e704c8210870e432041c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
