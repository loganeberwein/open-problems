import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3189 : run (boxR T) 60 131072 1966080 131072 131072 229376 237568 0x70824209e041c209087904209c2090827810870824e7082421c07820907041e4107084209e041c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3190 : run (boxR T) 60 393216 1835008 131072 262144 229376 237568 0x2090870801e401e0c1079e080e40e0c39c304209e0c1087904209c20908278108270824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
