import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2681 : run (boxR T) 60 131072 917504 131072 131072 401408 409600 0x1007801e7007801e42090827082421e04209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2682 : run (boxR T) 60 393216 786432 131072 262144 401408 409600 0x32090c380e7030e0c9e084039c30e0c082790c10783041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2683 : run (boxR T) 60 786432 524288 262144 524288 401408 409600 0xe0c3b041c0e0c3908327813082409ee04c0780c078301e704087209ec07024209e0824209c20c90827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
