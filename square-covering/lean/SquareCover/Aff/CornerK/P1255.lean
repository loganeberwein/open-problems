import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3354 : run (boxR T) 60 753664 720896 32768 65536 258048 262144 0x3001e09e00827900e039c1304e009c390c8130e78209080e70c380e42130e01c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3355 : run (boxR T) 60 589824 851968 65536 65536 253952 258048 0x20908270824209e082421c209082790824209c093820908270824e7024c8209324209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
