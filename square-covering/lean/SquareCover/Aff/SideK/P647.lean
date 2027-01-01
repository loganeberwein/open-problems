import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1859 : run (boxS T true true) 60 9142272 6782976 294912 294912 40960 49152 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1860 : run (boxS T true true) 60 7667712 7667712 589824 589824 40960 49152 0x3041e0c13b0241c2041c9082780902708421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1861 : run (boxS T true true) 60 7225344 8552448 147456 294912 40960 49152 0x1e01c1027903804e702421c841321e0409c2138209087241320841c9c10790241c8204c908727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1862 : run (boxS T true true) 60 7520256 8552448 147456 294912 40960 49152 0x30e0c01079004e7900241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
