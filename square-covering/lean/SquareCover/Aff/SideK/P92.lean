import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p286 : run (boxS T true false) 60 7741440 393216 73728 131072 16384 20480 0x101c3807270824e04320c9c209390c384c30e1380c380701e7030e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p287 : run (boxS T true false) 60 7888896 327680 73728 65536 16384 20480 0xe1e00793030e09c2093808270824e4e0c078301e430e03930c8324e038241c079c08720c90c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p288 : run (boxS T true false) 60 7888896 458752 73728 65536 16384 20480 0xe039e008279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
