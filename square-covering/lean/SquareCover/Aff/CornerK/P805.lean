import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2151 : run (boxR T) 60 131072 786432 131072 262144 90112 98304 0x30e0c0790304e701c0780701e4041e04c1079e0c38324304e04c139c3024209e0209082790c20907830824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2152 : run (boxR T) 60 393216 786432 131072 262144 90112 98304 0x304e0c107901c3810701e70c3830e4039e0824209c07810827041e4132041c9c070e01c3901304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
