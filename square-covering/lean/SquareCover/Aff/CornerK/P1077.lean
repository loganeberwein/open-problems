import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2887 : run (boxR T) 60 1114112 1441792 65536 131072 172032 180224 0x20c39082430e0c39c0c3830e780c3830e7030e01c00e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2888 : run (boxR T) 60 1245184 1441792 65536 131072 172032 180224 0x320c39038070e4c320c900e7830e0c3900e70c832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
