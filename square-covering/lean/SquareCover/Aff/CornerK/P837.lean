import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2230 : run (boxR T) 60 1179648 262144 131072 262144 98304 106496 0x701e009c0827900e701c02780872430e0c39e0430e0c39c10c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2231 : run (boxR T) 60 1441792 131072 131072 131072 98304 106496 0x8704209e009c1087904c3203907813038241e704c81072430e0c83241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
