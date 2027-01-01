import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4718 : run (boxR T) 60 1245184 983040 65536 65536 360448 368640 0x1070e0c39041c3830e70c3830e430e0c39e0c3830e430e0c9c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4719 : run (boxR T) 60 1376256 589824 65536 65536 360448 368640 0x20390270c3830e40e0c39e0c3830e430e0c39c30e0c90c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4720 : run (boxR T) 60 1376256 720896 65536 65536 360448 368640 0x2039080e70c3830e430e0c39e0c13830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
