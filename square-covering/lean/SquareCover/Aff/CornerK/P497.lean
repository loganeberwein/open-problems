import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1326 : run (boxS T true true) 60 3833856 8552448 294912 294912 24576 32768 0x824320c9e0041e401079c209082790138209082704e70024209e40139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1327 : run (boxS T true true) 60 3833856 9142272 294912 294912 24576 32768 0x8243209e020908279032090c8278070824209e70041e401079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1328 : run (boxS T true true) 60 4423680 8847360 294912 589824 24576 32768 0x107041e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
