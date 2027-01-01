import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1824 : run (boxS T true true) 60 7667712 7667712 589824 589824 32768 40960 0x107041e041c09027b01381324201c9c1078041e041c90107810727041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1825 : run (boxS T true true) 60 7225344 8552448 147456 294912 32768 40960 0x107041e041c107907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1826 : run (boxS T true true) 60 7520256 8404992 147456 147456 32768 40960 0x1070382409e08041e409c1072139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1827 : run (boxS T true true) 60 7520256 8699904 147456 147456 32768 40960 0x301c0902781027084e41308241e0241c9e01078070824209e40241e041c0e0908279c2090872108421c879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
