import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4187 : run (boxR T) 60 589824 1638400 65536 65536 311296 319488 0x41e00790c38304e7041c3810704e4204c9e0824304e01079c107041e01c107904c810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4188 : run (boxR T) 60 589824 1769472 65536 65536 311296 319488 0x209082700780e407041e0c09079e04209c0e090078021e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4189 : run (boxR T) 60 720896 1703936 65536 131072 311296 319488 0x3041e0c107901c10382783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
