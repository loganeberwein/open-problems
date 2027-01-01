import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5196 : run (boxR T) 60 196608 589824 65536 65536 409600 417792 0x30e0c390c83270c841e0c38304e41c0390279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5197 : run (boxR T) 60 196608 720896 65536 65536 409600 417792 0x30e0c390380e70c078301e4308241e0824c20939e0c3830e4024e0c209079c070e0c079082409c2093820930e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
