import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2373 : run (boxR T) 60 1703936 786432 131072 262144 122880 131072 0x107041e01c078430e0c39c10c3830e780c3830e7030e0c39e40139c0c3830e7030e0c39e030e1c079013813024e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2374 : run (boxR T) 60 1900544 655360 65536 131072 122880 131072 0x13084039e0039c07900e7021c0780701e40e0c39e009c078430e0c39c10c3830e7907 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
