import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p450 : run (boxS T true false) 60 8257536 524288 1179648 524288 49152 57344 0x30e0c3930c3830e4e30c381070e4c30e0c3938e0c3830e4c30e0c3938c30e03930c0393800e708240c39e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p451 : run (boxS T true false) 60 5898240 524288 1179648 524288 57344 65536 0x304e4c084c939301304e4e301304e4c04c13938e013024e4c030e4c0c393938c030e4c0c3939300c393030e4e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
