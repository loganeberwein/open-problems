import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3925 : run (boxR T) 60 360448 1900544 32768 65536 294912 299008 0x301e0c39041c10c380e7807040e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3926 : run (boxR T) 60 294912 1900544 32768 65536 299008 303104 0xe0390c3830e70c830e41e038430e0c39c30e0c390c832790c83241c1078320c390327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3927 : run (boxR T) 60 360448 1900544 32768 65536 299008 303104 0x7040e1e0c1079040e039c30e0c390c830e781070380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
