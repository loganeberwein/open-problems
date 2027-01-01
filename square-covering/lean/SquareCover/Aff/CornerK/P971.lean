import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2601 : run (boxR T) 60 1769472 1769472 65536 65536 131072 135168 0x2108704e041c3908421c3832704c138324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2602 : run (boxR T) 60 1769472 1769472 65536 65536 135168 139264 0x3041e0409c2090827904c10781070824209e7080e4209c0781027009e42090827041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2603 : run (boxR T) 60 1638400 1966080 65536 131072 131072 139264 0x3210c87041e041c0790c82430e0c39c10827820c390c38130e70832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
