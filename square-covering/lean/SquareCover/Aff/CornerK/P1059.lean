import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2835 : run (boxR T) 60 1114112 1245184 65536 65536 163840 167936 0x24e024c139304c3830e4e04c3830e4c30e0c39390c3830e70c3830e4c320903830e78320903830e70430e0c9e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2836 : run (boxR T) 60 1114112 1245184 65536 65536 167936 172032 0x24e024c13939027038304e4c130e0c3938130e0c3930c3830e4e409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
