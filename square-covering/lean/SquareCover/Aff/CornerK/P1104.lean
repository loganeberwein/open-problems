import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2960 : run (boxR T) 60 1703936 786432 131072 262144 188416 196608 0x1030e70420c39e01c07809070241e41304e0c39c30e04c1390c827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2961 : run (boxR T) 60 1966080 786432 131072 262144 188416 196608 0x10c80701e704201c079e01c07813024e41304e09c0701e024c09390c380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2962 : run (boxR T) 60 131072 1310720 131072 262144 188416 196608 0x30824209e082410c82701e01c079c2090c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
