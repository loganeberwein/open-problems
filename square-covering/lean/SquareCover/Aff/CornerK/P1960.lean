import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5179 : run (boxR T) 60 720896 1966080 65536 131072 401408 409600 0x10702409e0824320c079c0e0c390830e790830e42039c090c3830e7830e0c139038270c810701e4304e04c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5180 : run (boxR T) 60 917504 1703936 131072 131072 401408 409600 0x2039080e70c383041e40e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5181 : run (boxR T) 60 917504 1966080 131072 131072 401408 409600 0x93041e0830e41c1390c3830e702409c0827820390870c830e430e0c39e41308241e0c0e1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
