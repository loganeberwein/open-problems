import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2800 : run (boxR T) 60 1966080 1441792 131072 131072 155648 163840 0x30e041c107900c39c0327801c02790c1382700701e430e1e70c380701e4027009e00701e430e1c01c0790c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2801 : run (boxR T) 60 1835008 1835008 262144 262144 155648 163840 0x902702409e0830e430e0c39c20c390c3830e7b0824209c20c390830e7820903830e70830e4320c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
