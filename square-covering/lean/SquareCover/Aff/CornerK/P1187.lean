import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3177 : run (boxR T) 60 196608 1114112 65536 65536 229376 237568 0x3041e090387024c382093024e4320c39e01380e41c1304e0c10790879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3178 : run (boxR T) 60 196608 1245184 65536 65536 229376 237568 0x3041e0c390421c108780701e70c3830e4070e0421c39e082430e0c39c30e0901c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3179 : run (boxR T) 60 65536 1376256 65536 65536 229376 237568 0x20c908327041e04c381302409e430e0c1079c20c9083279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
