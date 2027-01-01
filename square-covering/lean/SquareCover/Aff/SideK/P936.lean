import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2701 : run (boxR T) 60 196608 655360 65536 131072 417792 425984 0x824209e04c209080e7904209c20908780908270824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2702 : run (boxR T) 60 131072 917504 131072 131072 417792 425984 0x30e0c901c0780701e704300e039e0c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2703 : run (boxR T) 60 393216 786432 131072 262144 417792 425984 0xe03930c3830e40e0c39e0c09007801e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2704 : run (boxR T) 60 655360 262144 131072 262144 417792 425984 0x70209e038240c8701e0c39c30e039020c9c2090827808270824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
