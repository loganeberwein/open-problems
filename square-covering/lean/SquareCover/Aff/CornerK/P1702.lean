import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4502 : run (boxR T) 60 1769472 1966080 65536 131072 335872 344064 0x30e090c82708421e084209c1082790c83241070e01c079c32090c3830e7830e0c390c38270830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4503 : run (boxR T) 60 1900544 1703936 65536 131072 335872 344064 0x30e0908270c13830e42039e03830e40e0c39c130e090c83279041c20390380e780e0c39083270c82421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
