import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1348 : run (boxS T true true) 60 1179648 8257536 1179648 1179648 49152 57344 0x107041e04c13b041c10781304ee0c38c30e3b041c107813041ec107041e041c107b83041e0107b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1349 : run (boxS T true true) 60 3538944 5898240 1179648 1179648 49152 57344 0x41c810272e030824209ec209082720824cbb0107807041ec809082702409e0824209c21087b02ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
