import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p305 : run (boxS T true false) 60 3538944 3670016 1179648 524288 57344 65536 0xc39c030e79c00327009e7b000701e7001c079ee000701e700c39ec00c39c030e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p306 : run (boxS T true false) 60 4866048 131072 147456 131072 0 8192 0x30e104c13830e70c3841304e0c39e0c3830e40701e00c39c030e79c30e0c3901c078030e700c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p307 : run (boxS T true false) 60 4866048 393216 147456 131072 0 8192 0x301e040c39c1030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
