import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3252 : run (boxR T) 60 196608 1966080 65536 131072 237568 245760 0x3040e039e0c08279040e039c30e0c390c38327808270380e4320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3253 : run (boxR T) 60 393216 1703936 131072 131072 237568 245760 0x30e090380e7041c10380e78304209e410380e70c3830e430e0c9e0209c0e0390c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3254 : run (boxR T) 60 393216 1966080 131072 131072 237568 245760 0x30e0390c3827041c3830e41070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
