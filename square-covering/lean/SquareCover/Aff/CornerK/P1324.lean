import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3549 : run (boxR T) 60 1179648 786432 131072 262144 270336 278528 0x1304e0c0790c381304e708241c30e03902781070421e407041e04c139e0c3830e430e039c1070421e0c39041c2107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3550 : run (boxR T) 60 1441792 786432 131072 262144 270336 278528 0x107041e0421c08790c381304e7041c1380701e430e04c139e0830e421c20c39087b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
