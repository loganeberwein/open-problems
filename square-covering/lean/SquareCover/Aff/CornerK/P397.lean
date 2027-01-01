import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1085 : run (boxS T true false) 60 8257536 3670016 1179648 524288 57344 65536 0xc079c00701e7b0030e700c39ee0030e700c39ec00c39c030e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1086 : run (boxS T true true) 60 294912 589824 294912 589824 0 8192 0x41c10790270107810702409e4041e0090279e040701e00c39c030e79c041e009027901c1078030e70240c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
