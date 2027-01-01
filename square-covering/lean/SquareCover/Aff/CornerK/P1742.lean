import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4609 : run (boxR T) 60 589824 393216 65536 131072 352256 360448 0x30e0c13908270c3830e41e04c38130e4209c30e0c3903830e7904c13813024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4610 : run (boxR T) 60 720896 393216 65536 131072 352256 360448 0x209070830e40e039e080e409c30e0c093903830e79041c2138090704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4611 : run (boxR T) 60 917504 262144 131072 262144 352256 360448 0x2039080e70c1383041e430e0c39e0380e430e0c39c30e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
