import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2117 : run (boxR T) 60 557056 1474560 32768 32768 81920 86016 0x84209e103209027808404e1e7041c80902724132024209c9e02108270e010790824209c3821087041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2118 : run (boxR T) 60 557056 1540096 32768 32768 81920 86016 0x8787041c81070e4107202409c39e00e01079021c38041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2119 : run (boxR T) 60 622592 1507328 32768 65536 81920 86016 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2120 : run (boxR T) 60 557056 1474560 32768 32768 86016 90112 0x2024c907208409c0c9078082420c39e4320841c0939c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
