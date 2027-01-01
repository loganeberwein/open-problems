import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1285 : run (boxS T true true) 60 4423680 5308416 294912 589824 8192 16384 0x107010780824209e40409e020908279e041c02409e02090827900902780824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1286 : run (boxS T true true) 60 3833856 6488064 294912 589824 8192 16384 0x107041e02409c090279041c1078209082702421e7041e04c1078209082708421e4041e0824209c210879c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
