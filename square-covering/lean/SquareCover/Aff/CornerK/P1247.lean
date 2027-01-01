import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3332 : run (boxR T) 60 917504 1835008 131072 262144 245760 253952 0x20908270c38240e09e0841082701e021c08279c209021c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3333 : run (boxR T) 60 1310720 1310720 262144 262144 245760 253952 0x107041e041c1027b00e41c04e0c39078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3334 : run (boxR T) 60 1310720 1835008 262144 262144 245760 253952 0xc830e70420c9e0c3830e409c30e0c0790380e7b041c210878070e0c390c138304e70c832410701e041c10879ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
