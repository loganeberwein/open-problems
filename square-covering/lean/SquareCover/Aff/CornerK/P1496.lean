import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3978 : run (boxR T) 60 589824 589824 65536 65536 303104 311296 0x30e0c390c3830e70c3830e430e0c9e0c3830e430e0c39c30e0c90c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3979 : run (boxR T) 60 589824 720896 65536 65536 303104 307200 0x1070824e041c1390824c3830e7041c38130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3980 : run (boxR T) 60 589824 720896 65536 65536 307200 311296 0x209070824209e08241c209390824c3820930e7041c0781070e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
