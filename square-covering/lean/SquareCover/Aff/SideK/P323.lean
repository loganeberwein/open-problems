import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p921 : run (boxS T true true) 60 4128768 7667712 589824 589824 40960 49152 0x30e01c07b013804e42039c38203903807041e701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p922 : run (boxS T true true) 60 3833856 8552448 294912 294912 40960 49152 0x30039e04c009e020908279013804e79009082780824209e7041c810724209c81072041c9087241321e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
