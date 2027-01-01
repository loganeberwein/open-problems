import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p341 : run (boxS T true false) 60 8257536 524288 1179648 524288 49152 57344 0x30e0c3930c3830e4e30c38070e4c30e0c3938e0c38301e4c30e0c3938c30e0c07930c00793800e70380e40c20939e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p342 : run (boxS T true false) 60 5308416 524288 589824 524288 57344 65536 0x30e4c0c3939300c393030e4e4e300c393030e4e4c030e4c0c393938e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
