import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3275 : run (boxR T) 60 720896 458752 65536 65536 245760 253952 0x20c390270e0c382420c39c32093900932703241e082430e09c1078082701e420c390270e0824320c39c139c0c903279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3276 : run (boxR T) 60 851968 131072 65536 131072 245760 253952 0x320c390270e0c3830e4209c09390c380930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
