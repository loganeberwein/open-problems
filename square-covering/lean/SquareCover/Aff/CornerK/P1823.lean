import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4819 : run (boxR T) 60 2031616 589824 65536 65536 368640 376832 0x209070c13813041e4209e03804e41c13041e04c079080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4820 : run (boxR T) 60 2031616 720896 65536 65536 368640 376832 0x10701e01c90c13813041e708410701e01c079e0413041e041c079c101c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4821 : run (boxR T) 60 1966080 917504 131072 131072 368640 376832 0x210704e0c39041c1078107041e704c13830e410701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
