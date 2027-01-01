import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2222 : run (boxR T) 60 262144 262144 262144 262144 98304 106496 0x10c3830e704321e0c3830e41c30e0c3907b041c20c90827830e0c3908270c3830e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2223 : run (boxR T) 60 131072 786432 131072 262144 98304 106496 0x30e0c39070c1383041e401e01079e0c3830e41c3041e0c1082790c138070824e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2224 : run (boxR T) 60 393216 786432 131072 262144 98304 106496 0x20c3901c8327030e41e0824c138209301e40c9c301e01c07907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
