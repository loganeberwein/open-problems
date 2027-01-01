import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2357 : run (boxR T) 60 2031616 1245184 65536 65536 118784 122880 0x30e0409c904c30e0c0793801e009c90132704039e70430e13041e00e0c9c0c879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2358 : run (boxR T) 60 1966080 1441792 131072 131072 114688 122880 0x2090827208421c09027908240c9c82103870240c9e70241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2359 : run (boxR T) 60 1703936 1703936 131072 131072 114688 122880 0x3041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2360 : run (boxR T) 60 1638400 1900544 65536 65536 114688 122880 0xc39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
