import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p381 : run (boxS T true false) 60 8257536 1572864 1179648 524288 49152 57344 0x107041e041c107b083240c9c10780c9027041ee041c1078107041ec090703830e409e04209c107ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p382 : run (boxS T true false) 60 5308416 1572864 589824 524288 57344 65536 0x1304e04c1390c83270c383241e040701e1c01c0787b041c13801c078700701e1ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
