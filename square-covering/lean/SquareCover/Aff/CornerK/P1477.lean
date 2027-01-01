import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3930 : run (boxR T) 60 655360 1179648 131072 131072 294912 303104 0x203908270830e409e0209c30e0c39082790824c38209082704e7041c10780c907041e4301e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3931 : run (boxR T) 60 589824 1376256 65536 65536 294912 303104 0x30e0c390c8327082409e0c3804e430e0c39c3204c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
