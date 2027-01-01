import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2071 : run (boxR T) 60 1703936 262144 131072 262144 73728 81920 0xc8701e104c1381304e7041304e04c139e0c3830e41c301e0c07903804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2072 : run (boxR T) 60 1966080 262144 131072 262144 73728 81920 0xc3830e7030e0c39e030e0c9c0c387901304e7030e0c39c0c3878070e41304e04c139e0c3830e4c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
