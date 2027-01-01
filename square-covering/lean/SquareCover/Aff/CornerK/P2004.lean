import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5292 : run (boxR T) 60 1900544 393216 65536 131072 417792 425984 0x107041e04209c10827902420c39c2090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5293 : run (boxR T) 60 2031616 393216 65536 131072 417792 425984 0x701e0409c10279024209c090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
