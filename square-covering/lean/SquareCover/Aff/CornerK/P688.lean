import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1837 : run (boxS T true true) 60 5308416 8257536 589824 1179648 57344 65536 0x107041e04c13b041c10781304ee0c38c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1838 : run (boxS T true true) 60 6488064 7667712 589824 589824 57344 65536 0x902704e041cb0c38e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1839 : run (boxS T true true) 60 6193152 8847360 294912 589824 57344 65536 0x107041e04c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1840 : run (boxS T true true) 60 6782976 8847360 294912 589824 57344 65536 0x409e041c2090827902090801e78090270832421e708421c84321321e0c209078209070c8421e40e09c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
