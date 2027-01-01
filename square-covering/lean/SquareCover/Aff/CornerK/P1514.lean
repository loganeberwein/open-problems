import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4024 : run (boxR T) 60 131072 1179648 131072 131072 303104 311296 0x3210704e041c1390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4025 : run (boxR T) 60 65536 1441792 65536 131072 303104 311296 0x10704e041c13904c8270830e4209e02409c3820930e420c9c30e0c3908279041c13820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4026 : run (boxR T) 60 196608 1376256 65536 65536 303104 311296 0xe0c390c3830e70c83241e0c383041e4320c9c132090279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
