import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2000 : run (boxR T) 60 458752 1703936 65536 131072 65536 73728 0x1c80e41072039e0041e10107801e79041c107208421c39041c820908270e7807010780409e407041e0090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2001 : run (boxR T) 60 393216 1966080 131072 131072 65536 73728 0x8421e102039080e780401e1e702409c8209083272409320832420c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
