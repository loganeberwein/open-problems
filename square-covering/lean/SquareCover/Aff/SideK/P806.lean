import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2332 : run (boxR T) 60 1703936 786432 131072 262144 114688 122880 0x107041e030e0c9c0c8784093024e0830e4c20c3939c10824c2093830e0c930c841e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2333 : run (boxR T) 60 1900544 655360 65536 131072 114688 122880 0x4c13830e7030e0c39e030e01c9c0c8790093820c3930830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
