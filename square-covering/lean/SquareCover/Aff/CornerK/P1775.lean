import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4700 : run (boxR T) 60 131072 786432 131072 262144 360448 368640 0x108270241e0824209c209079041c381070e70c3830e430e0c39e04c38130e430e0c39c30e0c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4701 : run (boxR T) 60 327680 655360 65536 131072 360448 368640 0x320c907041e0c82409c1079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
