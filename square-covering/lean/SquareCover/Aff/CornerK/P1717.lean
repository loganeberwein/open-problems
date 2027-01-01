import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4541 : run (boxR T) 60 1638400 655360 65536 131072 344064 352256 0xe0c3903830e70c3830e430e0c39e0c382430e09c32090827903830e40e0c39c30e0c90c827832090827082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4542 : run (boxR T) 60 1769472 655360 65536 131072 344064 352256 0x1070824209e0824209c0e0c39038327904c09027809027038240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
