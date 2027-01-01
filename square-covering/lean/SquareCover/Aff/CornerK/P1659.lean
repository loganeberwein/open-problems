import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4391 : run (boxR T) 60 917504 1441792 131072 131072 327680 335872 0xe0390c2107801e70209c20908278087080e4209e42090704e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4392 : run (boxR T) 60 589824 1703936 65536 131072 327680 335872 0x130e0c390c830e70c8324209e013801e430e0c39c132041c1390827908241c209078320c908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
