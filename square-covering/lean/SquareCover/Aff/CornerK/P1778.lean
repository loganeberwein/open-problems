import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4707 : run (boxR T) 60 589824 655360 65536 131072 360448 368640 0x108270824209e024209c2090380e79080e4209c30e0c3903830e7830e0c3903830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4708 : run (boxR T) 60 720896 655360 65536 131072 360448 368640 0x1070409e041c1082790c09078107080e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4709 : run (boxR T) 60 655360 917504 131072 131072 360448 368640 0x30e0c390c38301e70c38301e407041e041c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
