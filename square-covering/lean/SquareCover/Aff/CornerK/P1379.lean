import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3687 : run (boxR T) 60 229376 1900544 32768 65536 282624 286720 0x103870c380e4320c9e01c0e10c830e790c3830e4320c9c2090780e0390c8327082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3688 : run (boxR T) 60 196608 2031616 65536 65536 278528 282624 0xe090c3830e70c03878301e410380e70c824209e01c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
