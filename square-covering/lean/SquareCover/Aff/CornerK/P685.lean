import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1828 : run (boxS T true true) 60 6488064 8257536 589824 1179648 49152 57344 0x2090827208421c908240e09c8321327041e081324209c80e41321c0c393b041c107820c3930830e4ee0841c38132c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1829 : run (boxS T true true) 60 7667712 5898240 589824 1179648 49152 57344 0x20b0c10783041ee0c07807041ec10270421e024209c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1830 : run (boxS T true true) 60 8552448 5308416 294912 589824 49152 57344 0x72041c9041c810727041e041c81072410c870e041c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
