import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2552 : run (boxR T) 60 1736704 720896 32768 65536 131072 135168 0x4c138130e70130e0c39e030e0c9c0c87900c39380e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2553 : run (boxR T) 60 1802240 720896 32768 65536 131072 135168 0x2700e0c39e00e1c90c09381304e7030e1c841304e04c139e013024e084c39c04c3830e79041c383030e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
