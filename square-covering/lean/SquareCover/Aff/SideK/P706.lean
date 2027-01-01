import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2036 : run (boxR T) 60 655360 131072 131072 131072 73728 81920 0x1304e04c108279030e0c39c0c3830e780c3830e7030e0c39e704209c103830e781080e7030e0c39e4301e0320c079c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2037 : run (boxR T) 60 655360 393216 131072 131072 73728 81920 0x241e010790c3804e702039072404c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
