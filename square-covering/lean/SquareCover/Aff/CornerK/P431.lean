import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1165 : run (boxS T true true) 60 4128768 2949120 589824 589824 24576 32768 0x1070824209e041c20907b02409c209082780902708241ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1166 : run (boxS T true true) 60 4128768 4128768 589824 589824 24576 32768 0x10701078041e4041e01079e041c20390827b041c107041e041c9041c1078107278100e704c1381072420c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
