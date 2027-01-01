import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2841 : run (boxR T) 60 1441792 1441792 131072 131072 163840 172032 0x301e0c3904c203938093007830e41e701c38304e4301e01c0790701c3830e4039e01c3830e40c39c30e0c90c38301e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2842 : run (boxR T) 60 1179648 1835008 131072 262144 163840 172032 0x41e041c210790c10781070841e70824209c3830e41070e0c9e0c1078107041e430e041c1079c10720c9041c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
