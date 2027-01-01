import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5154 : run (boxR T) 60 1966080 262144 131072 262144 401408 409600 0x30e0390870c3830e421e084c2107904c13830e70c3830e421c30e0c39087821070841e41304e0c39e0841c20907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5155 : run (boxR T) 60 1638400 589824 65536 65536 401408 409600 0x4e0c1390c3830e7041c209078090701e4304e0c139e04c107810708241e430e0139c2107021e009c3904c107813041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
