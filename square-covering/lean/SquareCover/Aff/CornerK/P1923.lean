import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5084 : run (boxR T) 60 1769472 720896 65536 65536 393216 397312 0x108701e0c39041c21078209070209e70c3830e40827209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5085 : run (boxR T) 60 1769472 720896 65536 65536 397312 401408 0x209070209e009c39041c1078130241e70c3830e4209070209e0409c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5086 : run (boxR T) 60 1703936 917504 131072 131072 393216 401408 0x701e0241c107904209c1082782090c38070e70824320c39e70c38107041e41027041e02420c39c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
