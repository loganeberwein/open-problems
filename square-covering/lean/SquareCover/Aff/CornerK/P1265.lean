import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3382 : run (boxR T) 60 458752 1114112 65536 65536 253952 258048 0x209038270c8243209e0824209c209082790824209c209382090827082409e70824c382090270e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3383 : run (boxR T) 60 458752 1114112 65536 65536 258048 262144 0x2090c3830e7083241e082430e039c2090c832790c824c138209082704e70832430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
