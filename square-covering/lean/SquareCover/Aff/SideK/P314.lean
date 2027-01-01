import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p900 : run (boxS T true true) 60 3833856 5308416 294912 589824 32768 40960 0x902720824209c90824209c820908272700824209e4020908279e0824c8213241c02409e020908279009082780824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p901 : run (boxS T true true) 60 4423680 5308416 294912 589824 32768 40960 0x10704008279e041c0824209e0209082790209082780824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
