import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5494 : run (boxR T) 60 1966080 1310720 131072 262144 434176 442368 0x20c90409c0780902701e70824321e04c138304e430e039c0701e024209c02790c09383082409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5495 : run (boxR T) 60 1835008 1835008 262144 262144 434176 442368 0x20c107b01c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
