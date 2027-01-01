import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p248 : run (boxS T true false) 60 1179648 3670016 1179648 524288 57344 65536 0xc39c030e7b0030e700c39ee0030e700c39ec00c39c030e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p249 : run (boxS T true false) 60 3538944 3670016 1179648 524288 57344 65536 0x30e0c39c0c8279c00701e79c0030e700c39e7b0002701e7001c39ee0030e700c39ec00c39c030e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p250 : run (boxS T true false) 60 4866048 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
