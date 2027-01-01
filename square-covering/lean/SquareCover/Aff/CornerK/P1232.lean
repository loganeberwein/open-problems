import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3295 : run (boxR T) 60 1310720 786432 262144 262144 245760 253952 0x20908270824209e0c82410870421e0c39c2090421c087830e7b0824209c10878209021c07830e708240701e0c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3296 : run (boxR T) 60 1703936 131072 131072 131072 245760 253952 0x20901c38070e7082430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
