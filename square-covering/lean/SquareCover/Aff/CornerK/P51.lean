import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p145 : run (boxS T true false) 60 4423680 524288 294912 524288 49152 57344 0x213084e00c39c030e7930c384c30e138030e700c39e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p146 : run (boxS T true false) 60 1179648 524288 1179648 524288 57344 65536 0xc393030e4e3030e4c0c3938e030e4c0c3938c0c39301304e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p147 : run (boxS T true false) 60 3538944 524288 1179648 524288 57344 65536 0x30e4c0c3939300c393030e4e4e300c393030e4e4c030380e4e4c0824c93938e030e4c0c3938c024c09393030e4e3a (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
