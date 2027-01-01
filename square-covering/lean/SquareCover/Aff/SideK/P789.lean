import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2284 : run (boxR T) 60 786432 786432 262144 262144 106496 114688 0x41e10c1078301e7041c8107041e41072041c9e0c380e4209c04c93b0209c0107801e781303804e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2285 : run (boxR T) 60 1310720 262144 262144 262144 106496 114688 0x30e0c39070c3830e4e082430e0c39c0c3830e7b0c3830e4c320c390780c3830e7030e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
