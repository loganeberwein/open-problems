import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2470 : run (boxR T) 60 262144 524288 262144 524288 155648 163840 0x20c9304e01c07b040e039c320c90c83278209070ee04c382c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2471 : run (boxR T) 60 786432 524288 262144 524288 155648 163840 0x204c138130e4c30e0c390827b0c0907830e10830e70209ee080ec20bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2472 : run (boxR T) 60 1310720 262144 262144 262144 155648 163840 0x4e01c030e7b00c8272e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2473 : run (boxR T) 60 1179648 786432 131072 262144 155648 163840 0x103041e0c39c0c832780c38327021e7008721e02138321304e4c1304e04c1393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
