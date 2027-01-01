import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p929 : run (boxS T true true) 60 2949120 8257536 589824 1179648 49152 57344 0x10700e401079e04c00939027b0832430e01c9c10781304e04c9082704ee0c209082780824209ec2090870e08421cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p930 : run (boxS T true true) 60 4128768 7667712 589824 589824 49152 57344 0x30e303804e4209c209087820908272e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p931 : run (boxS T true true) 60 3833856 8552448 294912 294912 49152 57344 0x30e04c13907013804e4209c81070e041c908272413204c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
