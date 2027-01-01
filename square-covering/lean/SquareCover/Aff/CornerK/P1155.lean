import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3088 : run (boxR T) 60 393216 1835008 131072 262144 212992 221184 0x30e0c390c3830e70c3830e430e0c079e0c3830e430e0c39c3041e01c107901c138107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3089 : run (boxR T) 60 655360 1179648 131072 131072 212992 221184 0x30e0c39041c0780701e70c107809308241e40704209e01c0908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3090 : run (boxR T) 60 655360 1441792 131072 131072 212992 221184 0xe0390409c1082781082701e70c3830e4070e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
