import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2336 : run (boxR T) 60 262144 1572864 262144 524288 114688 122880 0x30e01c39070c13830c382409e4209e041c20907b0830e130e4c30e0c3938107041ee04209c107820908270ec320c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2337 : run (boxR T) 60 786432 1310720 262144 262144 114688 122880 0x870824209e082430e039c20c90327b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2338 : run (boxR T) 60 655360 1703936 131072 131072 114688 122880 0x32024c9027041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2339 : run (boxR T) 60 589824 1966080 65536 131072 114688 122880 0x30e0c930c384e0c3840c9c30e10790830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
