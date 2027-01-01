import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3565 : run (boxR T) 60 458752 1114112 65536 65536 270336 274432 0x8270824209e0209c209082790824209c382090c83270e70c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3566 : run (boxR T) 60 458752 1114112 65536 65536 274432 278528 0x27024209e0209c2090827908240e09c2093820908270e70824c3820930e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3567 : run (boxR T) 60 458752 1245184 65536 65536 270336 274432 0x10704e041c107904c07813009e701c1082780704209e410827084e04209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
