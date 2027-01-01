import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4185 : run (boxR T) 60 720896 1441792 65536 131072 311296 319488 0x10380e70c380e4320c39e041c0e0390c3830e790830e4209c0c907830e03908270c830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4186 : run (boxR T) 60 917504 1310720 131072 262144 311296 319488 0x20908270c380e43084209e0c0879e00782407041e01079c2090708241e009c2090827904c381070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
