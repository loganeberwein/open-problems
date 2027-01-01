import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3153 : run (boxR T) 60 393216 393216 131072 131072 229376 237568 0x20901c0780e70c07830e41087040e1e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3154 : run (boxR T) 60 131072 655360 131072 131072 229376 237568 0x30e04c10790c07830e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3155 : run (boxR T) 60 65536 917504 65536 131072 229376 237568 0x90832704209e082430e0c9c090279041c209078320c390703830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
