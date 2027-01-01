import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p462 : run (boxS T true false) 60 6635520 1310720 147456 262144 0 8192 0x3204c930e03241c10790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p463 : run (boxS T true false) 60 6930432 1179648 147456 131072 0 8192 0x3204c930e08324c83204c93241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p464 : run (boxS T true false) 60 6856704 1441792 73728 131072 0 4096 0xe0390c830e70c830e421e0c38301e430e041c139c30e041c1393908324c8327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
