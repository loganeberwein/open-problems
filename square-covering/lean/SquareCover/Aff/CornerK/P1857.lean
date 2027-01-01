import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4905 : run (boxR T) 60 1966080 262144 131072 262144 376832 385024 0x304e04c1390380e704c20907810708241e430e0c39e0824209c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4906 : run (boxR T) 60 1638400 655360 65536 131072 376832 385024 0x10701e041c39041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4907 : run (boxR T) 60 1769472 655360 65536 131072 376832 385024 0x10827041e041c107901c80872413041e041c09079c2101c07807278209041c07810701e70421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
