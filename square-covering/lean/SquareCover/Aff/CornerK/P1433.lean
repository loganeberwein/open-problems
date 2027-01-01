import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3823 : run (boxR T) 60 1376256 1441792 65536 131072 286720 294912 0xe10c078270824320c9e01c1087901c108780e4304e0c39c30e0c39024c13813009e781087084301e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3824 : run (boxR T) 60 1507328 1441792 65536 131072 286720 294912 0x1070421e0c3908420c39c0e1080e78107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
