import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p916 : run (boxS T true true) 60 2949120 6488064 589824 589824 40960 49152 0x201079038041e708324321e007807041e4041e041c1079c32104c87b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p917 : run (boxS T true true) 60 4128768 5308416 589824 589824 40960 49152 0x107041e041c01e009082790102780824209e7b041c8107241072041c9c107810720241c907041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
