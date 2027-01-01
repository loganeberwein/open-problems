import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4762 : run (boxR T) 60 1245184 1376256 65536 65536 360448 364544 0x1070421e04c1079041c1082783021e7040e09c20390c3830e7810708430e09e430e0908270c8241e0841c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4763 : run (boxR T) 60 1212416 1376256 32768 65536 364544 368640 0x90827041e08420c39c2090827902409c10278320c390827082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
