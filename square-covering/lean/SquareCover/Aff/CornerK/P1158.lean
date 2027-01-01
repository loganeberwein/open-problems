import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3096 : run (boxR T) 60 65536 196608 65536 65536 221184 229376 0x10870c80e4072039e0801e420c1079c320901c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3097 : run (boxR T) 60 196608 131072 65536 131072 221184 229376 0x7041e0c1027908430e0c39c2104c13830e7809038702430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3098 : run (boxR T) 60 131072 393216 131072 131072 221184 229376 0x30e0c10790c383041e704c09027809027038240e09e4070824209e00e42039c0e090c8279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
