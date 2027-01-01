import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p343 : run (boxS T true false) 60 6488064 524288 589824 524288 57344 65536 0x30384e4c0c824c3939300c393030e4e4e300c393030e4e4c030e4c0c393938e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p344 : run (boxS T true false) 60 8257536 524288 1179648 524288 57344 65536 0xc393030e4e3030e4c0c3938e0304e4c04c3938c0c3930304e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p345 : run (boxS T true false) 60 5308416 1572864 589824 524288 16384 24576 0x320c907041e04c13b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
