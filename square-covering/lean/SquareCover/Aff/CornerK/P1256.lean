import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3356 : run (boxR T) 60 589824 851968 65536 65536 258048 262144 0xe0390c830e70c8324e0380e4320c9c20902790324c382090270e70c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3357 : run (boxR T) 60 589824 983040 65536 65536 253952 258048 0x30209e0082790209c20908278108270824209e70824209c2090827820908270824209e42090827024e0824209c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
