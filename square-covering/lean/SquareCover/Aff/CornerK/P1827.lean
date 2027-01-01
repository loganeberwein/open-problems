import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4831 : run (boxR T) 60 655360 1441792 131072 131072 368640 376832 0x10701e041c10790409c10278090830e702420c39e701c078107041e410270409e02420c39c2090830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4832 : run (boxR T) 60 851968 1179648 65536 131072 368640 376832 0x30e0c390c3830e70832430e01c079e0c3830e4209c30e04c1390c38279082421c304e0390878213084e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
