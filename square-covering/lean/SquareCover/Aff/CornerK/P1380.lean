import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3689 : run (boxR T) 60 196608 2031616 65536 65536 282624 286720 0x30e0390c078301e701c0e10c3830e783040e039e40e0390c830e70c832409e0430e039c320c908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3690 : run (boxR T) 60 327680 1638400 65536 65536 278528 282624 0x3870824209e0c21082790c824209c209382090827082409e708241c3820908270e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
