import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3589 : run (boxR T) 60 327680 1638400 65536 65536 270336 274432 0x30e0390c210827830209e704209c2090827808270824209e420908270e0824209c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3590 : run (boxR T) 60 327680 1638400 65536 65536 274432 278528 0x30209e0c390209c209082780870824209e70824209c209382090827082409e40930e0824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
