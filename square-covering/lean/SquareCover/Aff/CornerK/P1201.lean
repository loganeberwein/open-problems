import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3215 : run (boxR T) 60 851968 131072 65536 131072 237568 245760 0x4e00790c830e70c8130e409e02404e0079c20907024e02039c320c3902790c80930e79082409c38320c390827024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3216 : run (boxR T) 60 983040 131072 65536 131072 237568 245760 0x20908270c8324e080e4209c32024c90790824c2090827820930209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
