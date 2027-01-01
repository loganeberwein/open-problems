import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4345 : run (boxR T) 60 589824 589824 65536 65536 331776 335872 0x1080e708241e02430e0c9c2090790c84c10781304e70c3830e41070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4346 : run (boxR T) 60 589824 720896 65536 65536 327680 331776 0x301e0c079041c10827810704209e7041c10827810704e4209070e08241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4347 : run (boxR T) 60 589824 720896 65536 65536 331776 335872 0x30e0c3901c10780704209e701c1078070409e4108270e08241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
