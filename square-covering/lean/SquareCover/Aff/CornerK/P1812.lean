import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4790 : run (boxR T) 60 262144 262144 262144 262144 368640 376832 0x30e0c139082704c381070e42039e0824209c090827b0c3830e430e0c39c2090c383278210c83270c3830e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4791 : run (boxR T) 60 131072 786432 131072 262144 368640 376832 0x107041e0409c1087908241c38209070e704c3830e430e0c39e0c3830e430e0c39c320c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
