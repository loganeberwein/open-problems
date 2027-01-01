import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2870 : run (boxR T) 60 1835008 262144 262144 262144 172032 180224 0x13041e04c0907b041c1382090827021ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2871 : run (boxR T) 60 1703936 786432 131072 262144 172032 180224 0x10c3870421e0c384c30e1390c382702421c0390c387830e130c3841e4304e0c39e041c20907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2872 : run (boxR T) 60 1966080 786432 131072 262144 172032 180224 0x108702421e0c30e1390c3830e70240e1c090c387830e1070c384e41304e0c9e08241c2107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
