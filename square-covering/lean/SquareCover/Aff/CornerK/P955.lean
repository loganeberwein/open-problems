import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2559 : run (boxR T) 60 1900544 589824 65536 65536 131072 139264 0x302409e02409c0e04c3903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2560 : run (boxR T) 60 1900544 720896 65536 65536 131072 135168 0x304e024c0e0c39027900e700e4c30e0c00e79030e78301e01c9038300e4e7021c8413084e0824c20939e404e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2561 : run (boxR T) 60 1900544 720896 65536 65536 135168 139264 0x3038300e4e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2562 : run (boxR T) 60 2031616 655360 65536 131072 131072 139264 0xe0c03939080e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
