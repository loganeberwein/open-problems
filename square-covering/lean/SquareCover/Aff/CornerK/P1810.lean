import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4786 : run (boxR T) 60 1900544 1441792 65536 131072 360448 368640 0x2701e02420c39c20c390830e790830e430e0c39c20c90c3830e78070e0c39038270c3832430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4787 : run (boxR T) 60 2031616 1441792 65536 131072 360448 368640 0x10270409e082430e01c079c090c830e790830e40701e04c139c20c390c381304e7830e0c390c8270c38304e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
