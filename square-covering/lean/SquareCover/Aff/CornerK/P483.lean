import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1287 : run (boxS T true true) 60 4423680 6488064 294912 589824 8192 16384 0x107010780824209e4041e020908279e041c041e020908279010780824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1288 : run (boxS T true true) 60 2949120 8257536 589824 1179648 8192 16384 0x107041e0430e0c39c10c3830e7b041c107810c3830e70430e0c39ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
