import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4295 : run (boxR T) 60 655360 1179648 131072 131072 319488 327680 0x30e0c390c3830e70c3830e4301e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4296 : run (boxR T) 60 589824 1441792 65536 131072 319488 327680 0x9070241e08241c209079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4297 : run (boxR T) 60 720896 1441792 65536 131072 319488 327680 0x30e0c390830e70c83241e0380e430e0c39c30e0c39032790241c107820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
