import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5171 : run (boxR T) 60 655360 1179648 131072 131072 401408 409600 0x701e01c3904c1078102704209e70c107809027041e4107041e02409c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5172 : run (boxR T) 60 655360 1441792 131072 131072 401408 409600 0x30e04c1079038304e7041c0907809027041e4302409e02409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5173 : run (boxR T) 60 917504 1310720 131072 262144 401408 409600 0x32090c38070e703830e4320c39e0804e4209c1301e041c10790804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
