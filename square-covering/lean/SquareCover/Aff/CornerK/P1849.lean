import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4884 : run (boxR T) 60 393216 917504 131072 131072 376832 385024 0x30e090708241e04c1390c38301e70841c2107813041e407041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4885 : run (boxR T) 60 655360 262144 131072 262144 376832 385024 0xe0c390c3830e70c3830e4320c9e0c383243209c30e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4886 : run (boxR T) 60 917504 262144 131072 262144 376832 385024 0x10704e04c39041c3830e70c3830e430e0c39e041c107830e41087041e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
