import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1154 : run (boxS T true true) 60 4128768 1769472 589824 589824 16384 24576 0x107041e041c107b0241c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1155 : run (boxS T true true) 60 2949120 3538944 589824 1179648 16384 24576 0x107041e041c107b041c10780e1070c380e41ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1156 : run (boxS T true true) 60 4128768 2949120 589824 589824 16384 24576 0x1070824209e041c2090827b0804e4209c10782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
