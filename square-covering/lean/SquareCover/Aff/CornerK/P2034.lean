import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5367 : run (boxR T) 60 1703936 393216 131072 131072 425984 434176 0x30e01c079041c10781082704209e70c13807041e41070409e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5368 : run (boxR T) 60 1900544 65536 65536 65536 425984 434176 0x30e01c079041c10781304e70c380701e41070421e04c139e041c107830e430e09c107041e0c390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5369 : run (boxR T) 60 1900544 196608 65536 65536 425984 434176 0x90830e7082420c39e0830e430e01c079c20c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
