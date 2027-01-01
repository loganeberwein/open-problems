import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2493 : run (boxR T) 60 1376256 1179648 65536 131072 122880 131072 0x901c3830e4c30e0c9030e783210c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2494 : run (boxR T) 60 1507328 1179648 65536 131072 122880 131072 0x10c38327043209e01c1087904c138130e41c30e01c39380701e0c39070c3832404c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2495 : run (boxR T) 60 1441792 1441792 131072 131072 122880 131072 0x210078270c824201c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2496 : run (boxR T) 60 1179648 1703936 131072 131072 122880 131072 0x130e04c3908270c8241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2497 : run (boxR T) 60 1114112 1966080 65536 131072 122880 131072 0x70e02430e1c090c38790830e4c0c3938327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
