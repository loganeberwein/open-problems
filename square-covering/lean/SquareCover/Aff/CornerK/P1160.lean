import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3102 : run (boxR T) 60 65536 851968 65536 65536 221184 229376 0xe0c079080e70c07808724304e04c20390279e01c0878087243024e024c0e0c908279c0e090830e409c32107821070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3103 : run (boxR T) 60 65536 983040 65536 65536 221184 229376 0x908270c824209e0824209c0e09038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3104 : run (boxR T) 60 196608 917504 65536 131072 221184 229376 0x10827040e0c9e024209c20908279041c209027820390270c381301e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
