import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5316 : run (boxR T) 60 1441792 1835008 131072 262144 417792 425984 0x209080e701c107830e430e0c39e082409c03907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5317 : run (boxR T) 60 1703936 1310720 131072 262144 417792 425984 0x90270241e0824070e0c39c10c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5318 : run (boxR T) 60 1966080 1310720 131072 262144 417792 425984 0x2090827024209e0824209c0827808270e4093082409e0824c0e09080e79c30e0c90383240e039c0c3832780c3832701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
