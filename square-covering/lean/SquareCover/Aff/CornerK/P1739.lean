import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4602 : run (boxR T) 60 393216 262144 131072 262144 352256 360448 0x20c90827041e0c824209c1087904c13820907041e7041c381070e4130e041c39e0c380e409c30e0c139087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4603 : run (boxR T) 60 131072 786432 131072 262144 352256 360448 0x2090c87041e08241c1079041c381070e70c3830e430e0c39e04c381070e430e0c39c30e0c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
