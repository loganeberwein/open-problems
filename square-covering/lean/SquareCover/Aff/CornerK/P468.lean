import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1249 : run (boxS T true true) 60 3244032 9142272 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c10780902702409e4107041e02409c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1250 : run (boxS T true true) 60 3833856 7372800 294912 294912 0 8192 0x20908272041c810724107204c9c10790824209c810721041c87041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
