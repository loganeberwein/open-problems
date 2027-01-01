import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3191 : run (boxR T) 60 655360 1179648 131072 131072 229376 237568 0x304e0c079038304e701c1082780704209e410827038243209e04209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3192 : run (boxR T) 60 655360 1441792 131072 131072 229376 237568 0x320c904c138304e70c380e4108270209e041c08279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3193 : run (boxR T) 60 917504 1310720 131072 262144 229376 237568 0x30e0c390c3830e70c3830e4301e1e0380e41c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3194 : run (boxR T) 60 786432 1835008 262144 262144 229376 237568 0x107041e043209c1087b041c2107821082704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
