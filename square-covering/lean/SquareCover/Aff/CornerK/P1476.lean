import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3928 : run (boxR T) 60 327680 2031616 65536 65536 294912 303104 0xe0390c3830e70c1078301e41070380e430e0c39e01c10380e79e08240e039c30e0c3901c1038783041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3929 : run (boxR T) 60 458752 1966080 65536 131072 294912 303104 0x1070824209e041c10827908240e09c30e0390c078301e782108270382430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
