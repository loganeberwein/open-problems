import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2279 : run (boxR T) 60 1114112 1769472 65536 65536 102400 106496 0x908270e0841c07203908279024c820907024e70c841e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2280 : run (boxR T) 60 1245184 1703936 65536 131072 98304 106496 0x21070078404e1e0c3901381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2281 : run (boxR T) 60 1114112 1900544 65536 65536 98304 102400 0x108787084209c8107082409e420908272084209c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2282 : run (boxR T) 60 1114112 1900544 65536 65536 102400 106496 0x1070824209e02108790840e09c32090132780703824209e7009027241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
