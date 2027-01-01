import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4850 : run (boxR T) 60 1376256 1114112 65536 65536 368640 376832 0x107041e04c1390c3827041c1381304e430e09e04c38130e4209c30e0c39080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4851 : run (boxR T) 60 1343488 1245184 32768 65536 368640 372736 0x30e0c39080e70832420c39e0c3830e4130e04c39c20c390c38327908241c090780930824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
