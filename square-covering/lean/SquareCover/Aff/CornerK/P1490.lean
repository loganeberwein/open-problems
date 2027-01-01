import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3961 : run (boxR T) 60 1966080 1966080 131072 131072 294912 303104 0x210c382700780e4087041e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3962 : run (boxR T) 60 131072 262144 131072 262144 303104 311296 0x13041e04c1390c3830e70c3830e430e09e0c8324209c20907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3963 : run (boxR T) 60 393216 262144 131072 262144 303104 311296 0x20907041e0841c1079041c107810704e7041c381070e430e0c39e04c38130e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
