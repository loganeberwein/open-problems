import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3330 : run (boxR T) 60 917504 1310720 131072 262144 245760 253952 0x2130380e4209e04c20907900e70c830e40e039c2090c3830e7820908270c38240e039e430380e4e04c209079e041c10827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3331 : run (boxR T) 60 655360 1835008 131072 262144 245760 253952 0x30e0c390c380e70c3830e430e0c39e0c382430e09c30e03901c07830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
