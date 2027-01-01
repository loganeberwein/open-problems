import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p452 : run (boxS T true false) 60 8257536 524288 1179648 524288 57344 65536 0xc393030e4e3030e4c0c3938e030e4c0c3938c0c3930304e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p453 : run (boxS T true false) 60 5013504 1572864 294912 524288 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
