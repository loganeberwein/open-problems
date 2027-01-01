import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2728 : run (boxR T) 60 393216 262144 131072 262144 434176 442368 0x1c0780701e70c078301e430e01c139e0824c38209027024e41c027b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2729 : run (boxR T) 60 131072 655360 131072 131072 434176 442368 0x2090082780209e70c0e0c3903830e7803930c3830e4304e0c03939e420c3908270c3830e4e0c3830e420c9c320c939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
