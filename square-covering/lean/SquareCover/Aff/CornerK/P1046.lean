import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2798 : run (boxR T) 60 1703936 1441792 131072 131072 155648 163840 0x3021e0c079009c0902780c390c3870830e430e1e70c38130e40270409e030e430e1c0e0c390c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2799 : run (boxR T) 60 1966080 1179648 131072 131072 155648 163840 0x30e09070c0784e084c1390c382701c384c30e13830e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
