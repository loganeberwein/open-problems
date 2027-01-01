import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1788 : run (boxS T true true) 60 8552448 8847360 294912 589824 24576 32768 0x1070824209e041c1079041c20908278107041e7040c39e0430e0c39c2090c3830e78107041e404c139c2041c107907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1789 : run (boxS T true true) 60 9142272 8552448 294912 294912 24576 32768 0x102704039e041c107901304e7040c39c1030e78107041e404c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
