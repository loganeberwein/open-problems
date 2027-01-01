import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2317 : run (boxR T) 60 2031616 1245184 65536 65536 106496 114688 0x2101c07830e701078408704321e0c079e021c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2318 : run (boxR T) 60 1966080 1441792 131072 131072 106496 114688 0x13041e0c90c0780e70072404c9c8302409e409032720c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2319 : run (boxR T) 60 1703936 1703936 131072 131072 106496 114688 0xc39027030e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2320 : run (boxR T) 60 1638400 1966080 65536 131072 106496 114688 0x101c07870c8241087021e039e0c39081304e4c20c84c213938103830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
