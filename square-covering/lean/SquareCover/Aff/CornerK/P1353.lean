import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3620 : run (boxR T) 60 262144 262144 262144 262144 278528 286720 0x1301e0c3901c38130e70c3830e430e0c9e0c3830e430e0c9c32090827b0c824209c2090782107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3621 : run (boxR T) 60 131072 786432 131072 262144 278528 286720 0x30e0c390c3830e70c1078304e430e0c39e0c3830e4320c9c30e0c3903827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3622 : run (boxR T) 60 393216 655360 131072 131072 278528 286720 0x1070e041c39041c38130e704c13830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
