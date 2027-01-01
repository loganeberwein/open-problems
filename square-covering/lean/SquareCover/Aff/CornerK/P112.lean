import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p303 : run (boxS T true false) 60 4128768 3670016 589824 524288 49152 57344 0xc3820930e70321e0070e42093209c0c39079c021c0780c9070241e7b001c078107041e700701e04c139ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p304 : run (boxS T true false) 60 1179648 3670016 1179648 524288 57344 65536 0xc39c030e7b00301e7001c39ee0030e7001c00e79ec000c39c079c00701e7ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
