import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3537 : run (boxR T) 60 622592 983040 32768 65536 270336 274432 0x20902704e0824209c09390c2090827809308242039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3538 : run (boxR T) 60 589824 983040 65536 65536 274432 278528 0x3041e084c1390027830209e704209c20908278108270c3830e4320c9e4209082704e0824209c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
