import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5023 : run (boxR T) 60 983040 1441792 65536 131072 385024 393216 0x10702409e080e409c0e0c3903830e790c10780902708324209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5024 : run (boxR T) 60 655360 1703936 131072 131072 385024 393216 0x3209087041e041c3908421c138130e70c8243209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5025 : run (boxR T) 60 655360 1966080 131072 131072 385024 393216 0x304e0c90c8270c3830e40e1e0841c21390c8243209c10781070e70c8243209c08782108701e4213084e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
