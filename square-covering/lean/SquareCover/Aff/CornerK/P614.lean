import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1651 : run (boxS T true true) 60 5898240 3538944 1179648 1179648 57344 65536 0x20907041e04c3b041c103830e7830ee0c380701ec30e01c3bb04320c9c0827830ec0701e0cb8320c3b0830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1652 : run (boxS T true true) 60 7667712 1179648 589824 1179648 57344 65536 0x107041e041c210827b041c1078107041ee041c1078209070c83241ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
