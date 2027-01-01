import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1822 : run (boxS T true true) 60 7372800 8552448 294912 294912 40960 49152 0x90279004e703824209c0721087804e01c90813270e41320241c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1823 : run (boxS T true true) 60 7372800 9142272 294912 294912 40960 49152 0x10041e7041c20908278209082724090270832421e08240e09c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1824 : run (boxS T true true) 60 7962624 8847360 294912 589824 40960 49152 0x107041e0c830e41c20c907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
