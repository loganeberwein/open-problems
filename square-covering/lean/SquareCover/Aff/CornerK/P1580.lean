import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4190 : run (boxR T) 60 655360 1966080 131072 131072 311296 319488 0x210708241e041c107904c138304e708241c2090827821070841e41070824209e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4191 : run (boxR T) 60 917504 1835008 131072 262144 311296 319488 0x13041e0824c1390c3830e7041c1078107041e4304e0c39e0c3830e420c9c30e0c390380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
