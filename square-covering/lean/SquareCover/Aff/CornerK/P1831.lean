import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4840 : run (boxR T) 60 983040 1966080 65536 131072 368640 376832 0x21087041e01c390843209c0e10c3830e7810700e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4841 : run (boxR T) 60 1114112 1114112 65536 65536 368640 376832 0x107041e041c139041c10781070e704c3830e430e0c39e0c3830e430e0c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4842 : run (boxR T) 60 1114112 1245184 65536 65536 368640 376832 0x30e0c39041c0781070e70c3832430e0c39e0c38107041e41304e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
