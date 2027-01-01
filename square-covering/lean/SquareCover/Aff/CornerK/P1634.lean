import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4328 : run (boxR T) 60 393216 393216 131072 131072 327680 335872 0x30e0c3908270c8324209e0c3830e4209c320c908279041c1078107041e704209c1078090827041e413041e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4329 : run (boxR T) 60 131072 786432 131072 262144 327680 335872 0x1070e041c39041c381070e70c3830e430e0c39e041c381070e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
