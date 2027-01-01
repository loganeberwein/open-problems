import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4451 : run (boxR T) 60 1441792 786432 131072 262144 335872 344064 0x107041e041c1079041c1078107041e7041c13830e41070e0c39e041c10781070e4107041e04c39c1070e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4452 : run (boxR T) 60 1638400 131072 65536 131072 335872 344064 0x108270209e0420c9c0790241c20938209070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
