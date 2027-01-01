import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3365 : run (boxR T) 60 983040 655360 65536 131072 253952 262144 0x701e0c3904c38210701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3366 : run (boxR T) 60 917504 917504 131072 131072 253952 262144 0x209038270c0780e4070421e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3367 : run (boxR T) 60 1179648 262144 131072 262144 253952 262144 0x3204c1390380e70c3830e430e0c39e0380e430e0c39c3021e0c39021c20908278070824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3368 : run (boxR T) 60 1441792 262144 131072 262144 253952 262144 0x30e04c13908270c381304e4209e082430e0c9c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
