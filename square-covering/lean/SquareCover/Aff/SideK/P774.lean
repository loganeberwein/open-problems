import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2238 : run (boxR T) 60 917504 786432 131072 262144 98304 106496 0xc82701c10780409e42108270824209e020908279e0421c1304e041c2090790c830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2239 : run (boxR T) 60 1310720 262144 262144 262144 98304 106496 0x304e04c1390704c3830e41e082430e0c39c10c3830e7b0c3830e4c30e0c90c3830e780c3830e7030e0c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
