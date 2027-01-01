import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2155 : run (boxR T) 60 655360 655360 131072 131072 90112 98304 0x30e0c9027084e0c380e420c9c09030e79020908272704c10278103832704209e404e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2156 : run (boxR T) 60 655360 917504 131072 131072 90112 98304 0x90704e0841c107904209c810827041e70830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
