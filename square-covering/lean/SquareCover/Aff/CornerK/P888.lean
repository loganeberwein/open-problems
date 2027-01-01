import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2375 : run (boxR T) 60 1441792 655360 131072 131072 114688 122880 0x2010790c383240c9c32102780c3830e7030e0c39e704080e700e0c39e030e0c39c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2376 : run (boxR T) 60 1441792 917504 131072 131072 114688 122880 0x130841e00390790c138041e70039380e0c390270c3830e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2377 : run (boxR T) 60 1703936 262144 131072 262144 114688 122880 0x2107080e430e039e01c07810270e421c08270e01c102790c804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
