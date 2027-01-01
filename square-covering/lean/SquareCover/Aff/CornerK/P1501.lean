import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3993 : run (boxR T) 60 1179648 786432 131072 262144 303104 311296 0x90708240e039e0382430e039c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3994 : run (boxR T) 60 1441792 655360 131072 131072 303104 311296 0x1070e0832420c9c1079041c3820c908327041e70832420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3995 : run (boxR T) 60 1441792 917504 131072 131072 303104 311296 0x9070e0c830e420c9c09079041c3820c908327041e70c830e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
