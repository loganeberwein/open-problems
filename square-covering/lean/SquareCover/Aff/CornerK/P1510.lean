import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4016 : run (boxR T) 60 1638400 589824 65536 65536 303104 311296 0x320c390c830e70832409e0c380e40e09c130e0c10790c38304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4017 : run (boxR T) 60 1638400 720896 65536 65536 303104 311296 0x30e041c1390c38130e70832420c9e0c380e430e039c1070e0c1079041c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
