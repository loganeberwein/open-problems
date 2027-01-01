import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1828 : run (boxS T true true) 60 7225344 9142272 147456 294912 32768 40960 0x907210421c8701e041c1079084c841c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1829 : run (boxS T true true) 60 7520256 8994816 147456 147456 32768 40960 0x1078107082421e40409e041c210879e0107802409e4041e00908279c090272084c90824209c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1830 : run (boxS T true true) 60 7520256 9289728 147456 147456 32768 40960 0x780409e4041e01c090279e0041e401079c107208421c902409c821087279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
