import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2963 : run (boxR T) 60 393216 1179648 131072 131072 188416 196608 0x21021c3830e703209e0430e0c9c079041c30e0c39380e03930c3830e4e708430e0c93084039e084c10c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2964 : run (boxR T) 60 393216 1441792 131072 131072 188416 196608 0x30e0c9041c38327041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2965 : run (boxR T) 60 262144 1835008 262144 262144 188416 196608 0x2108704209e084209c0e0390c827b0824209c38107040e1ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
