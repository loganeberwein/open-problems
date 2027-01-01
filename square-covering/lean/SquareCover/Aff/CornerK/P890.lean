import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2381 : run (boxR T) 60 1966080 393216 131072 131072 114688 122880 0x2041c908327041e0c107824041e1c02409c9010727908324072020c9c9c380e103870107240c9e70c3824320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2382 : run (boxR T) 60 1638400 655360 65536 131072 114688 122880 0x20904c1382130e4c130e0c39030e7830e01c90c3830e70c8430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
