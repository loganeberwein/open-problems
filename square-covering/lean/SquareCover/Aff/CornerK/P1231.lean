import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3292 : run (boxR T) 60 1179648 393216 131072 131072 245760 253952 0x20c39070830e41e0420c39c10830e790c3809304e7030e41c0907810830e70420c39e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3293 : run (boxR T) 60 1441792 131072 131072 131072 245760 253952 0x20908270824209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3294 : run (boxR T) 60 1441792 393216 131072 131072 245760 253952 0x20c39070830e41e08430e0c39c210c3830e790c38093024e70830e41c20c39078210c3830e7084320c39e430e024c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
