import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1337 : run (boxS T true true) 60 3833856 8847360 294912 589824 32768 40960 0x2401e09e02090827900e090382780824201c9e70824209c842108721e0c0e090827808107241320c9e404e0139c30e107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1338 : run (boxS T true true) 60 4423680 8847360 294912 589824 32768 40960 0x107041e0c3841c30e107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1339 : run (boxS T true true) 60 1179648 5898240 1179648 1179648 40960 49152 0x30e030ec0c3bb01078041ec107041e041c107b8041e0c3b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
