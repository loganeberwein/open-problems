import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3032 : run (boxR T) 60 851968 458752 65536 65536 204800 212992 0x10830e7024e080e4009e0c09038279c20c900930e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3033 : run (boxR T) 60 983040 393216 65536 131072 204800 212992 0xe01c00e790430e1c03901c090c3827803824209e7830e130c3840841e0139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3034 : run (boxR T) 60 655360 655360 131072 131072 204800 212992 0x704e041c20907904c38130e704c107810702409e4304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
