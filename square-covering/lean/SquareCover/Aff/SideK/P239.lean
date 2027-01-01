import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p687 : run (boxS T true false) 60 6488064 3670016 589824 524288 57344 65536 0x1c079c00701e7b0007009e7000c39c030e79ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p688 : run (boxS T true false) 60 8257536 3670016 1179648 524288 57344 65536 0xc079c00701e7b0030e700c39ee0030e700c39ec00c39c00701e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p689 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 16384 24576 0xcb02e01c38107041ec30e01c07bb0c041e0107b820c3b013830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p690 : run (boxS T true true) 60 589824 2949120 589824 589824 16384 24576 0x209078041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
