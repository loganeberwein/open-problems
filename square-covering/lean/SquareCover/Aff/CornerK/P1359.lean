import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3636 : run (boxR T) 60 851968 655360 65536 131072 278528 286720 0x209082704209e0824209c20c907904209c2090c380e78209082708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3637 : run (boxR T) 60 983040 655360 65536 131072 278528 286720 0x304209e041c0879041c209027810270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3638 : run (boxR T) 60 917504 917504 131072 131072 278528 286720 0x320241c1390c38070e70c0827830e42108270824209e021c0e0390380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
