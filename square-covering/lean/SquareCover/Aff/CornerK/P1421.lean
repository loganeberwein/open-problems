import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3791 : run (boxR T) 60 163840 1900544 32768 65536 286720 290816 0x10704e0241c13904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3792 : run (boxR T) 60 229376 1900544 32768 65536 286720 290816 0xe0390c3830e70c3830e40c9e040e039c30e0c390c832790c830e41c107830e0c390c8327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3793 : run (boxR T) 60 196608 1900544 65536 65536 290816 294912 0x30e0c390c832703241e0c380e430e0c39c320c9079041c1078320c907041e7041c3810704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
