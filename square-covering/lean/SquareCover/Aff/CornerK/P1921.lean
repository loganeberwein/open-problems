import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5077 : run (boxR T) 60 1441792 917504 131072 131072 393216 401408 0x30e041c07901c078108270409e70c3830e4070e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5078 : run (boxR T) 60 1703936 131072 131072 131072 393216 401408 0x2090270c3830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5079 : run (boxR T) 60 1703936 393216 131072 131072 393216 401408 0x10708241e041c2090790c3830e708241c04e04c1390827820139082704c13813041e42039e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5080 : run (boxR T) 60 1966080 262144 131072 262144 393216 401408 0x30e0c3908270c138304e40e0c39e082409c209027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
