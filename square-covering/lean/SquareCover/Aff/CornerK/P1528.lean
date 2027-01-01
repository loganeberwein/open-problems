import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4060 : run (boxR T) 60 589824 1441792 65536 131072 303104 311296 0x304e0c1390c830e704c81324209e007801e430e0c139c10704e041c13908327903241c09078320c390708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4061 : run (boxR T) 60 720896 1441792 65536 131072 303104 311296 0x107040e039e0c107903842039c30e0c390c83278103870c380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
