import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4925 : run (boxR T) 60 983040 1114112 65536 65536 376832 385024 0x30e0c3903830e70c3830e4304e0c39e0c3830e430e0c39c0e090c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4926 : run (boxR T) 60 983040 1245184 65536 65536 376832 385024 0x20c390c3830e708243209e0c832430e0c9c20390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4927 : run (boxR T) 60 851968 1441792 65536 131072 376832 385024 0x1070e0c39041c380701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
