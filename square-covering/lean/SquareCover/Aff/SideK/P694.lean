import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2002 : run (boxR T) 60 589824 1179648 65536 131072 65536 73728 0x104c1387041304e1e041c1079030e41c0c3901078780701e101304e701c078404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2003 : run (boxR T) 60 720896 1179648 65536 131072 65536 73728 0x104c13827041304e1e041c1079030e41c0c390780701e0c901304e701c078404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
