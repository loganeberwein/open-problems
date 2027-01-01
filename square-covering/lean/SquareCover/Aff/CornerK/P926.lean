import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2479 : run (boxR T) 60 2031616 983040 65536 65536 122880 131072 0x107080e4201079e08041e4201079c1070824209e08421c39041c20908278210870e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2480 : run (boxR T) 60 262144 1310720 262144 262144 122880 131072 0x41e01390c380e704c813241e0c3830e4320c9c3b04209c038327809303830e421ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
