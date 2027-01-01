import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4235 : run (boxR T) 60 589824 589824 65536 65536 319488 323584 0x2090704e0841c390c3830e7041c107813041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4236 : run (boxR T) 60 589824 589824 65536 65536 323584 327680 0x30e0c39070841e08241c1390c3830e7041c07810701e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4237 : run (boxR T) 60 589824 720896 65536 65536 319488 323584 0x7041e01c1027908240e039c209082782090380e7083241e704209c3810870e41070e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
