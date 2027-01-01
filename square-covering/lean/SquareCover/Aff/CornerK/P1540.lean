import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4090 : run (boxR T) 60 2031616 1769472 65536 65536 303104 311296 0x20901c087830e70c38241087040e039e01c108279e04209c210c1078070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4091 : run (boxR T) 60 1966080 1966080 131072 131072 303104 311296 0x30e09041c10878301e70c1078301e41080e70382430e0c39e00e09c2108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4092 : run (boxR T) 60 131072 262144 131072 262144 311296 319488 0x10701e041c10790c3830e70c3830e430e0c39e0c3830e4209c20907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
