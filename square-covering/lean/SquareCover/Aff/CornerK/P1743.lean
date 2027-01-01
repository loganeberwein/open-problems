import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4612 : run (boxR T) 60 589824 589824 65536 65536 352256 360448 0x30e0c390c3830e70c3830e430e0c39e0c3830e4301e01c079c30e0c390c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4613 : run (boxR T) 60 589824 720896 65536 65536 352256 360448 0x209080e7080e430e0c39e082430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4614 : run (boxR T) 60 720896 655360 65536 131072 352256 360448 0x1082704209e04209c209082790824209c0e0c3903830e7820390380e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
