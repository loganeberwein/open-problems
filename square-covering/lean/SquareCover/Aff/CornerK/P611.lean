import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1643 : run (boxS T true true) 60 7667712 3538944 589824 1179648 49152 57344 0x209070c841e041c0907b01c108278070e4041e0c9c32090782090827041ee041c1078107041ec209087041e0841c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1644 : run (boxS T true true) 60 8847360 2949120 589824 589824 49152 57344 0x1070841e041c107b083241c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
