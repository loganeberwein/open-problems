import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3789 : run (boxR T) 60 65536 1900544 65536 65536 286720 294912 0x30e0c390c3830e70c078301e4304209e01c108279e0c3830e430e0c39c301e0c07901c209080e78082708240e039e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3790 : run (boxR T) 60 65536 2031616 65536 65536 286720 294912 0x1070e041c1390c38130e70c3830e430e0c39e0241c13820c90704e4130e04c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
