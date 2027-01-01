import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1877 : run (boxS T true true) 60 8699904 4866048 147456 147456 49152 57344 0x10720409c90420c9c38209082701e7041e08421c38107041e421087041e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1878 : run (boxS T true true) 60 8699904 5160960 147456 147456 49152 57344 0x1072041c9041c810727041e01c83241072041c39c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1879 : run (boxS T true true) 60 8552448 5603328 294912 294912 49152 57344 0x1072024209c07908324072041c9c0782090827041e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
