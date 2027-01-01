import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3937 : run (boxR T) 60 917504 1835008 131072 262144 294912 303104 0x3041e0c39041c107807041e708421c093810708421e4130e041c139e041c813041e420c9c20390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3938 : run (boxR T) 60 1179648 1310720 131072 262144 294912 303104 0x2102708241e0409c21082790c3820c39070241e704c3810704e430e04c139e0c8070e4320c39c20c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
