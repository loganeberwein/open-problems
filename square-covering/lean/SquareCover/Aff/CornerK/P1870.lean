import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4937 : run (boxR T) 60 1114112 1114112 65536 65536 376832 385024 0x908270380e42039e03830e40e0c39c30e01c390c381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4938 : run (boxR T) 60 1114112 1245184 65536 65536 376832 385024 0x30e03903830e70c82430e0c39e0c830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4939 : run (boxR T) 60 1245184 1179648 65536 131072 376832 385024 0x9027082409e03830e420c39c30e0c3903830e790824209c090827820c390c3830e70830e4320c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
