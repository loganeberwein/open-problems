import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3439 : run (boxR T) 60 688128 720896 32768 65536 262144 266240 0x20c9082704e01c3830e4204c9c1390c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3440 : run (boxR T) 60 753664 720896 32768 65536 262144 266240 0x8270830e4209e0c0e090c38304e790824209c2090827820908270830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3441 : run (boxR T) 60 720896 720896 65536 65536 266240 270336 0x10708241e0409c2090279041c107820902702409e70824209c213820908270e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
