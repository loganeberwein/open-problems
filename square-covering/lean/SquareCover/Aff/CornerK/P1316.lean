import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3530 : run (boxR T) 60 851968 393216 65536 131072 270336 278528 0x20390380e70c83241e03830e40e0c39c320c90790c83241c1078320c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3531 : run (boxR T) 60 983040 393216 65536 131072 270336 278528 0x20908270824209e04209c0e039080e7908241c2090380e782090827083240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3532 : run (boxR T) 60 589824 655360 65536 131072 270336 278528 0x20908270241e08324209c209079041c107810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
