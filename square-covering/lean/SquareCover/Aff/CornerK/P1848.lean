import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4882 : run (boxR T) 60 131072 786432 131072 262144 376832 385024 0x2107080e421e041c21079041c1381082704e70c07830e4209c32107821304e430e0c39e0c3830e430e0c39c30e0c90827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4883 : run (boxR T) 60 393216 655360 131072 131072 376832 385024 0x1070409e0409c108279041c20907820907080e41e70409c13809082708241e421070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
