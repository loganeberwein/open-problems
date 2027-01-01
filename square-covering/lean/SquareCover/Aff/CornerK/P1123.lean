import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3008 : run (boxR T) 60 262144 1835008 262144 262144 196608 204800 0x1070e0c9041c3832708430e09e041c3832410701e0c39c30e0390c8327b080e43209c1078108704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3009 : run (boxR T) 60 589824 1114112 65536 65536 196608 204800 0x209080e70c3830e430e0c39e03830e40e0c1079c1070e041c3904c381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
