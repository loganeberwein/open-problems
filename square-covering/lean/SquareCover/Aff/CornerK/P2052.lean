import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5417 : run (boxR T) 60 65536 589824 65536 65536 434176 442368 0xe0c390c3830e70c38304e41e0c38301e4320c9c13204c390380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5418 : run (boxR T) 60 65536 720896 65536 65536 434176 442368 0x20c390c830e70c3813009e40e0c079e03804e40e039c130209e0409c10827901c1078107080e409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5419 : run (boxR T) 60 196608 655360 65536 131072 434176 442368 0x130841e0c10790209c20903830e7810827082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
