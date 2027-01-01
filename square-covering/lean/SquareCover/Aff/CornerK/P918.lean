import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2458 : run (boxR T) 60 1703936 262144 131072 262144 122880 131072 0x130e0c90c3827080e4209e021c07810701e43209c30e0c390380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2459 : run (boxR T) 60 1966080 131072 131072 131072 122880 131072 0x93041e0c830e41c0e0c3903879013810703840e1e70832409c2090782093041e409027041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
