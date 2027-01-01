import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3990 : run (boxR T) 60 1179648 262144 131072 262144 303104 311296 0x30e0c3903830e70c3830e43041e0c1079e08324320c9c304e0c2090790c38304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3991 : run (boxR T) 60 1441792 131072 131072 131072 303104 311296 0x1027041e0824209c10790824209c107820c90c830e7024209e70c38070e41070e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3992 : run (boxR T) 60 1441792 393216 131072 131072 303104 311296 0x1070e03240c9c1079041c3809027041e703830e4320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
