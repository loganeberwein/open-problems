import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4822 : run (boxR T) 60 131072 1179648 131072 131072 368640 376832 0x10827041e08241c09079041c1078107041e7041c080e781070421e420908708241e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4823 : run (boxR T) 60 131072 1441792 131072 131072 368640 376832 0x30e01c3901c38107041e70c3830e430e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4824 : run (boxR T) 60 327680 1179648 65536 131072 368640 376832 0x2090830e702420c9e0c3830e41c20c390790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
