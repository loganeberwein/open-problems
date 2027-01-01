import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3075 : run (boxR T) 60 1179648 262144 131072 262144 212992 221184 0x2090830e7082420c39e009c0781304e410704e09c02700c39e04c107904c101380e78300e039e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3076 : run (boxR T) 60 1441792 262144 131072 262144 212992 221184 0x210830e70420c39e020c39c030e78210704e42090870841e04c39c027009e04c139041c107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3077 : run (boxR T) 60 1310720 786432 262144 262144 212992 221184 0x107041e041c107b041c10781070421ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
