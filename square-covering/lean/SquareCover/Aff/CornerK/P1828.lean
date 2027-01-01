import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4833 : run (boxR T) 60 983040 1179648 65536 131072 368640 376832 0xe090c8270c380e42039e0c830e430e09c20c390c82790c38243209c2090878210870841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4834 : run (boxR T) 60 851968 1441792 65536 131072 368640 376832 0x10701e041c1079040c9c102780c90c3830e702420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4835 : run (boxR T) 60 983040 1441792 65536 131072 368640 376832 0x2107041e024209c102790824209c10830e7820c390383270830e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
