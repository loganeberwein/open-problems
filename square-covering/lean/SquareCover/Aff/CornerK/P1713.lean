import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4531 : run (boxR T) 60 1179648 786432 131072 262144 344064 352256 0x107041e041c39041c1078130e70c3830e430e0c39e041c3830e4130e0c39c30e0c390c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4532 : run (boxR T) 60 1441792 655360 131072 131072 344064 352256 0x30e0c90c38270c824209e082421c210790c824209c20908782107041e708421c1078107041e4107041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
