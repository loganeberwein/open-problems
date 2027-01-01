import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p175 : run (boxS T true false) 60 1474560 2359296 294912 262144 0 8192 0x10704e0241c09390c83270c83241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p176 : run (boxS T true false) 60 1474560 2883584 294912 262144 0 8192 0x30e041c107901c1078107084209e701c09027810827080e420c39e4090704e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p177 : run (boxS T true false) 60 2064384 2359296 294912 262144 0 8192 0x30e041c10790c078107041e70c1078107041e410704e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
