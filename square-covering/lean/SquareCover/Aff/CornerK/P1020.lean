import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2727 : run (boxR T) 60 1376256 1245184 65536 65536 151552 155648 0x139302138130e4e04c13830e4c301e0c39390c8704c3830e4c070e0c393830e0c900e70c840e0c39e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2728 : run (boxR T) 60 1507328 1114112 65536 65536 147456 155648 0x9027083041e420c1079e0381070e40e041c39c3210c879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
