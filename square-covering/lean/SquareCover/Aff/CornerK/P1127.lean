import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3017 : run (boxR T) 60 131072 131072 131072 131072 204800 212992 0x10704e0c901c382704c382421e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3018 : run (boxR T) 60 131072 393216 131072 131072 204800 212992 0x70e0420c39c1030e79032430e09c090c387830e1070c384e70c38027009e4090c3870421e0c384c30e139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3019 : run (boxR T) 60 393216 131072 131072 131072 204800 212992 0x30e0c10279038302409e70241c0e10878210870e4102708421e08421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
