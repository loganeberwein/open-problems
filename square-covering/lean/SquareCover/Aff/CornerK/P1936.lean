import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5117 : run (boxR T) 60 1441792 1835008 131072 262144 393216 401408 0x87041e0380e40e0c39c30e10409c10278082704209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5118 : run (boxR T) 60 1703936 1310720 131072 262144 393216 401408 0x10382703824304e01c1079e01c3807041e41070e0241c09079c32041c1390c380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5119 : run (boxR T) 60 1966080 1310720 131072 262144 393216 401408 0x107041e082430e0c39c20901c10783009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5120 : run (boxR T) 60 1835008 1835008 262144 262144 393216 401408 0x10704e04c107b041c10780708241ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
