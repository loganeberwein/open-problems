import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2373 : run (boxR T) 60 1310720 262144 262144 262144 114688 122880 0xc903270304e4e030e0c39c0c3830e7b0c1381304e41c1304e024c209079083278210078301e70832407201c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2374 : run (boxR T) 60 1179648 786432 131072 262144 114688 122880 0xe0c3930c3830e4e0c38324c21079070c824c10781030e70430e0c9e401e1e040c3830e70321e01c9c041e103804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
