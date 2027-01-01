import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2624 : run (boxR T) 60 1507328 589824 65536 65536 139264 147456 0x210704e04c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2625 : run (boxR T) 60 1507328 720896 65536 65536 139264 143360 0x32107009e0209c080e79030e70209c082780872430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2626 : run (boxR T) 60 1507328 720896 65536 65536 143360 147456 0x30e0c3930c3830e4e0c3830e41c30e0c90790870c3830e41c30e0c907832107009e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2627 : run (boxR T) 60 1441792 917504 131072 131072 139264 147456 0x32090c827041e041c390c82400e1c87209c10781070e70c82430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
