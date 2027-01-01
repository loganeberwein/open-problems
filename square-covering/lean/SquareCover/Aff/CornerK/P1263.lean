import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3378 : run (boxR T) 60 1966080 786432 131072 262144 253952 262144 0x30e0c3901c07830e70c3830e40701e0c39e041c10780701e41304e041c21079c10870421e01c07904c13821027038409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3379 : run (boxR T) 60 131072 1179648 131072 131072 253952 262144 0x2108270421e04209c0790c20938209070824e701c3830e4209308240e039e0824209c210380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
