import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4298 : run (boxR T) 60 917504 1310720 131072 262144 319488 327680 0x209038270c108278301e42108270824209e0209c20908279e01c107801e41304e04c1079c130e08241c09390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4299 : run (boxR T) 60 589824 1638400 65536 65536 319488 327680 0x30e0c39083270824209e0c38304e4320c39c3204c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
