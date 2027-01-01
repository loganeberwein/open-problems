import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1137 : run (boxS T true true) 60 589824 2949120 589824 589824 8192 16384 0x107041e041c107b041c209082781070824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1138 : run (boxS T true true) 60 589824 4128768 589824 589824 8192 16384 0x1030e7040c39e0c3830e41c30e0c3907b040c39c10027830209e7830e0c39070c09078308241e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
