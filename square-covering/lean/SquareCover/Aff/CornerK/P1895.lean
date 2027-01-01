import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5010 : run (boxR T) 60 1900544 851968 65536 65536 389120 393216 0x90827041e084320c39c2090832790241c09078320930e70c38090701e410704e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5011 : run (boxR T) 60 1900544 983040 65536 65536 385024 393216 0x901c078301e7080e4070e041c079e0830e40701e041c139c20c390209c1027830209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5012 : run (boxR T) 60 2031616 851968 65536 65536 385024 389120 0x21070841e041c390c107813041e70841c213830e40708421e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
