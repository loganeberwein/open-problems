import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2102 : run (boxR T) 60 950272 1376256 32768 65536 77824 81920 0x10720c13904c8107272007824041e039c041c901327901072404c9c383024e01079041c8070409e70e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2103 : run (boxR T) 60 1015808 1376256 32768 65536 77824 81920 0x840e09e1004e03900e78300e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2104 : run (boxR T) 60 983040 1507328 65536 65536 73728 81920 0x87870840e09c09078070824209e420901c8041e72084209c3203904c8279e00421e10209007827801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
