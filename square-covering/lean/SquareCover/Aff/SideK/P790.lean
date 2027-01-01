import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2286 : run (boxR T) 60 1310720 786432 262144 262144 106496 114688 0x21304e04c079070c0780701e4209e040701e01c9c101c87b0c3830e41c321030e78070ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2287 : run (boxR T) 60 1835008 262144 262144 262144 106496 114688 0x107041c84321e0c3830e4c0930e0c090790c87b041c0c3907830e0c90708241ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
