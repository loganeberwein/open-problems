import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2242 : run (boxR T) 60 1703936 655360 131072 131072 98304 106496 0x1070e0c390420c39c0832780c870e7032408720c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2243 : run (boxR T) 60 1638400 917504 65536 131072 98304 106496 0x1070409e0072432007240c9c9c07900c9070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2244 : run (boxR T) 60 1769472 851968 65536 65536 98304 106496 0x3201390704e080e4c10720c10790c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2245 : run (boxR T) 60 1736704 950272 32768 32768 98304 102400 0x1320c09079070324e0c138304e409c20390270e04c321087904c83041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
