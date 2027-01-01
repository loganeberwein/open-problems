import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4599 : run (boxR T) 60 2031616 1703936 65536 131072 344064 352256 0x10830e70420c39e0830e430e09c20c390c382790c381304e410701e0c9c30e04c1390c38278209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4600 : run (boxR T) 60 1966080 1966080 131072 131072 344064 352256 0x30e0c390c38027009e70c38302409e430e009c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4601 : run (boxR T) 60 131072 262144 131072 262144 352256 360448 0x30e0c390c3830e70c8324209e0c3830e42039c2090c80e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
