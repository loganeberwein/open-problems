import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5031 : run (boxR T) 60 851968 2031616 65536 65536 385024 389120 0x2090827041e041c390824209c10781070e70c383243209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5032 : run (boxR T) 60 851968 2031616 65536 65536 389120 393216 0x3041e02409c209082790c10781070824209e702409c10781070e409027041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
