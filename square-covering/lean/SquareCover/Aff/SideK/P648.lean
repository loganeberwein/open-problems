import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1863 : run (boxS T true true) 60 7225344 8994816 147456 147456 40960 49152 0x20107908041e7041c81324102721e0c0907810272410708421e02409c9c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1864 : run (boxS T true true) 60 7225344 9289728 147456 147456 40960 49152 0x900e70107810724072041c9e0107810704e4041e041c9c9 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1865 : run (boxS T true true) 60 7520256 9142272 147456 294912 40960 49152 0x100240079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1866 : run (boxS T true true) 60 7962624 8847360 294912 589824 40960 49152 0x107041e0c3830e41c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1867 : run (boxS T true true) 60 8847360 7667712 589824 589824 40960 49152 0x107041e04209c10827b024209c10782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
