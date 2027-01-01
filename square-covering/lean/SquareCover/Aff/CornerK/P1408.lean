import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3760 : run (boxR T) 60 1933312 65536 32768 65536 290816 294912 0x10c3832701e0321c07903830e41c30e0c39027830e0c39070c3830e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3761 : run (boxR T) 60 1900544 196608 65536 65536 286720 294912 0x2090c3830e7043209e082430e0c9c108279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3762 : run (boxR T) 60 1998848 65536 32768 65536 286720 290816 0x3210c3830e70430e0c9e0430e0c39c0c87904c0e03907820930c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
