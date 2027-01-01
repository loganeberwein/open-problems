import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2348 : run (boxR T) 60 1245184 2031616 65536 65536 114688 118784 0x304e0903830e708421c20c90278130843209e410704e0c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2349 : run (boxR T) 60 1245184 2031616 65536 65536 118784 122880 0x10c07870240701e039e0c30e10879041c209082783041e70324070e09c10878130e0390c8270c38241e409070e08241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2350 : run (boxR T) 60 1441792 1703936 131072 131072 114688 122880 0x210870c210780e43041e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
