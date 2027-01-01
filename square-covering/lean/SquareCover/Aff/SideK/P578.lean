import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1668 : run (boxS T true true) 60 7962624 7372800 294912 294912 16384 24576 0x2041c20107908041e790c810708041e4201079e700e4209c380721041c87041e42090827041e041c8410721c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1669 : run (boxS T true true) 60 7962624 7962624 294912 294912 16384 24576 0x2041c090279081070240079e702409c21382041c9081327041e4090270e08421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
