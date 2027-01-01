import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4573 : run (boxR T) 60 917504 1966080 131072 131072 344064 352256 0xe0c3901c07810701e70c3830e407041e041c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4574 : run (boxR T) 60 1179648 1179648 131072 131072 344064 352256 0x1070841e0c079041c107830e70841c1381304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4575 : run (boxR T) 60 1179648 1441792 131072 131072 344064 352256 0x21070841e0c139041c13830e708421c209087813041e4108270c3824209e0c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4576 : run (boxR T) 60 1376256 1179648 65536 131072 344064 352256 0x21087041e041c1079084209c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
