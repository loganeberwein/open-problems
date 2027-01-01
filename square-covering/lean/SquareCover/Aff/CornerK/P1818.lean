import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4805 : run (boxR T) 60 1114112 851968 65536 65536 368640 376832 0x30e0c390c3830e70c83243209e0c38324320c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4806 : run (boxR T) 60 1114112 983040 65536 65536 368640 376832 0x30e04c390c3830e70c3830e430e0c9e0c3830e430e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4807 : run (boxR T) 60 1245184 851968 65536 65536 368640 376832 0x9082703830e420c39e0c383041e430e0c39c130e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
