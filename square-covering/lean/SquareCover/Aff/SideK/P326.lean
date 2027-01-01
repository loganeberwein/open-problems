import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p927 : run (boxS T true true) 60 2949120 5898240 589824 1179648 49152 57344 0x824209e0039c20908327b0830ee001e40e01079c20c90c8107278041e0107901078041e701c8410721ec0701e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p928 : run (boxS T true true) 60 4128768 5898240 589824 1179648 49152 57344 0x30e0c3b0824209c3820c9083270ee041c1078107007801e4041e01079ec3201c90c810727041e041c8107241c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
