import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3539 : run (boxR T) 60 720896 851968 65536 65536 270336 278528 0x30e0c10790c8327081324041e01079e01c1078041e410704e041c1079c130e0824209c390102780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3540 : run (boxR T) 60 720896 983040 65536 65536 270336 278528 0x103801e7041c2107807041e41072041c0939e041c041e0079041c20902780870824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
