import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2554 : run (boxR T) 60 1736704 720896 32768 65536 135168 139264 0x30241e0841c03832790270841c380270e40c39e0209c082780872430e0c39c087210c381304e790241c38327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2555 : run (boxR T) 60 1802240 720896 32768 65536 135168 139264 0x1308304e4e038301e4c13009e0039c0c82790130e79038302409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2556 : run (boxR T) 60 1638400 917504 65536 131072 131072 139264 0x32090c827041e041c390c8243209c10781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
