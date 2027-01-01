import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2381 : run (boxR T) 60 1310720 1310720 262144 262144 122880 131072 0xe0903827041c3830e420c9e01c8430e0c9304e04c103279c2090c078070e7b08241c13810c3830e70421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2382 : run (boxR T) 60 1179648 1703936 131072 131072 122880 131072 0x2090704e08241c1390c8132708324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2383 : run (boxR T) 60 1114112 1966080 65536 131072 122880 131072 0x320243209c1079030e4c03938130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
