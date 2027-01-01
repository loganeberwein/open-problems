import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3855 : run (boxR T) 60 589824 720896 65536 65536 294912 303104 0x10704e01c390c3830e70c3830e430e0c9e01c3830e430e0c39c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3856 : run (boxR T) 60 720896 589824 65536 65536 294912 303104 0x301e0c07901c1380704e704c38130e430e0c39e0c078301e40704e01c39c130e04c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
