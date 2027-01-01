import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4845 : run (boxR T) 60 1245184 1245184 65536 65536 372736 376832 0x107041e02409c02790c13810708241e701c383041e413041e024209c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4846 : run (boxR T) 60 1114112 1376256 65536 65536 368640 376832 0x130e0c90c3830e70c8243209e0c830e430e0c39c0e0c90830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4847 : run (boxR T) 60 1114112 1507328 65536 65536 368640 376832 0x9027041e041c390241c1078130e70c383243209e0824c380e130e430e0c9c20c90830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
