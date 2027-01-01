import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p6 : run (boxS T false false) 60 786432 524288 262144 524288 24576 32768 0x101c078301e70380e4087021e01c079e030e4c0c393830e0c3930c3830e4e4c0c393030e4e0c3830e4c30e0c39393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p7 : run (boxS T false false) 60 524288 524288 524288 524288 32768 40960 0x2104c13808270209e70c808421e41320209c2090c80e79e32 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p8 : run (boxS T false false) 60 524288 524288 524288 524288 40960 49152 0x30e090213084e7021087240824c9e32 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p9 : run (boxS T false false) 60 524288 524288 524288 524288 49152 57344 0x3201c10793232 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p10 : run (boxS T false false) 60 524288 524288 524288 524288 57344 65536 0x4c93232 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
