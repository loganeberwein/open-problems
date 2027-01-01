import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4910 : run (boxR T) 60 1900544 589824 65536 65536 376832 385024 0x4e01390827041c20907810701e420139e04c10781070241e4209c2107009e01c904c13813041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4911 : run (boxR T) 60 1900544 720896 65536 65536 376832 385024 0x87209041c2107820907009e708240827209e0824027021e0209c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4912 : run (boxR T) 60 2031616 589824 65536 65536 376832 385024 0x2090708241e08241c0e013908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
