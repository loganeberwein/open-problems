import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4729 : run (boxR T) 60 1966080 393216 131072 131072 360448 368640 0x10708241e04c20390790c3830e7038304e41c304e04c390380e78304e0c13902704c3832430e0c39e4304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4730 : run (boxR T) 60 1703936 786432 131072 262144 360448 368640 0x320390c3830e70c210783041e430e0c1079e041c078070e4107041e041c139c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
