import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p399 : run (boxS T true false) 60 7372800 786432 294912 262144 8192 16384 0x902702409e080e40e0c39c0e0c390c3830e7902420c9c2093830e0c390c83270c84e7024209c213830e0c3930e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p400 : run (boxS T true false) 60 7815168 262144 147456 262144 8192 16384 0x20903209c2138082704e70c383241e0c3830e4320c9c320c9390c3830e4c30e0c39380701e0c39301c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
