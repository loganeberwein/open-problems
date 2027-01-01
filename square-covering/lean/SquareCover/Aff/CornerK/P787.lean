import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2099 : run (boxR T) 60 1966080 393216 131072 131072 81920 90112 0x30e0c3930c3830e40e0c39e01c8430e0c39c10c3830e790870c38430e0c39c10c3830e780c3830e7030e0c39e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2100 : run (boxR T) 60 1703936 655360 131072 131072 81920 90112 0x30e0c1390380e704c1078130241e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
