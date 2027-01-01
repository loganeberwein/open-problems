import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1834 : run (boxS T true true) 60 7667712 8257536 589824 1179648 49152 57344 0x107041e0824c13b041c00902790107808242039e7810700907807038304e409e420139ee0c382c130241e0c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1835 : run (boxS T true true) 60 8847360 8257536 589824 1179648 49152 57344 0x107041e041c107b041c107804c139070830e4ee041c1078107041ec1070e041c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1836 : run (boxS T true true) 60 5898240 5898240 1179648 1179648 57344 65536 0x10720cb20c3832c20bb020c3b0830eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
