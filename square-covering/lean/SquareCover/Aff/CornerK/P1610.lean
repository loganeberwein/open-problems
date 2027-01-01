import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4269 : run (boxR T) 60 2031616 589824 65536 65536 319488 327680 0x3041e0c390c107830e70c8087041e43208421c1079e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4270 : run (boxR T) 60 2031616 720896 65536 65536 319488 327680 0x3041e0c390c107830e70c830e4320c39e0380e430e039c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4271 : run (boxR T) 60 1900544 851968 65536 65536 319488 327680 0x9027041e0c383041e430e0c1079c20c39083279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
