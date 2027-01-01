import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3700 : run (boxR T) 60 589824 1245184 65536 65536 278528 286720 0xe0390c3830e70c830e4209e038430e039c30e0c0790c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3701 : run (boxR T) 60 720896 1179648 65536 131072 278528 286720 0x3040e1e0c07900e09c30e0390c3830e78090827038240701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3702 : run (boxR T) 60 655360 1441792 131072 131072 278528 286720 0x30e0390c3830e7041c20908278107084209e4107007801e41304e0c139e041c2090107801e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
