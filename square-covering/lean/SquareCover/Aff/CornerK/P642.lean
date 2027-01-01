import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1717 : run (boxS T true true) 60 7372800 7667712 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1718 : run (boxS T true true) 60 7962624 7372800 294912 294912 0 8192 0x20908272041c1079082420c9c8107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1719 : run (boxS T true true) 60 7962624 7962624 294912 294912 0 8192 0x20908272041c10790824209c8107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
