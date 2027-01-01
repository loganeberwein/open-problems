import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2030 : run (boxR T) 60 393216 262144 131072 262144 73728 81920 0x9070241e01c20907908304e7038304e41e04320c39c0780c3830e7020c9e407201c9c30e01c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2031 : run (boxR T) 60 65536 655360 65536 131072 73728 81920 0x30401e0079e0c079041c041e01079009082780824209e7810701027804209e40824209e020908279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2032 : run (boxR T) 60 196608 655360 65536 131072 73728 81920 0x30e0c3901c078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2033 : run (boxR T) 60 131072 917504 131072 131072 73728 81920 0x1070409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
