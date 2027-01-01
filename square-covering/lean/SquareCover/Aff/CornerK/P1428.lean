import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3810 : run (boxR T) 60 458752 1966080 65536 131072 286720 294912 0x70421e0c107904209c2090380e781070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3811 : run (boxR T) 60 589824 1179648 65536 131072 286720 294912 0x320c39027041e0c3830e4320c39c0c9079041c107810704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3812 : run (boxR T) 60 720896 1179648 65536 131072 286720 294912 0x870380e4209e0c10c380e790824209c209078210827080e420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
