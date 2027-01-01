import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3842 : run (boxR T) 60 393216 262144 131072 262144 294912 303104 0x107041e041c1079041c1381070e704c3830e430e0c39e0c3830e430e0c39c30e0c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3843 : run (boxR T) 60 131072 786432 131072 262144 294912 303104 0x30e0c390c3830e7080e430e0079e0c38070e4107041e04c139c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
