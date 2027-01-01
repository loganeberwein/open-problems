import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2924 : run (boxR T) 60 720896 1245184 65536 65536 184320 188416 0x9038130e7030e0c9e0430e0c39c08790c87021c3832403930c824e0824c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2925 : run (boxR T) 60 655360 1441792 131072 131072 180224 188416 0x30e0c9041c3830e708430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2926 : run (boxR T) 60 851968 1114112 65536 65536 180224 188416 0x1070824209e08421c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2927 : run (boxR T) 60 851968 1245184 65536 65536 180224 184320 0x1300e4e03830e4c30e0c900e79087038324039c210c3830e78210c3830e703209e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
