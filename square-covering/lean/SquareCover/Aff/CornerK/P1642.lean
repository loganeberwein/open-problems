import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4350 : run (boxR T) 60 720896 720896 65536 65536 327680 335872 0x20390c3830e70c3830e430e01c39e0c3830e4301e0c079c30e0c3901c02781070209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4351 : run (boxR T) 60 589824 917504 65536 131072 327680 335872 0x1082704209e04209c20908279082430e0c39c30e0c390c3830e780e0390c3830e70c3830e4301e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
