import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5182 : run (boxR T) 60 1310720 1310720 262144 262144 401408 409600 0x320c390830e70824209e0830e40e09c20c390c3830e7b03830e4209c30e0c390380e782090c830e70824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5183 : run (boxR T) 60 1179648 1835008 131072 262144 401408 409600 0x209e0904c138308241e7080e4209c209027808270c380e4209e4130e0241c39e0c830e430e0c39c2090c827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
