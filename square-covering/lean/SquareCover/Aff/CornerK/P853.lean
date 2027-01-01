import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2276 : run (boxR T) 60 1310720 1310720 262144 262144 98304 106496 0x10702409e082421c09007827b0380e42039c3204c9013278301e0390421c807041e70409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2277 : run (boxR T) 60 1114112 1638400 65536 65536 98304 106496 0x209070e04c20938070384209e4209c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2278 : run (boxR T) 60 1114112 1769472 65536 65536 98304 102400 0x824041e09e010879041c2039082780824209e7024c8209080e72430e04c82404c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
