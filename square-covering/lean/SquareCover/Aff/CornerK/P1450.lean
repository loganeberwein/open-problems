import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3865 : run (boxR T) 60 1507328 131072 65536 131072 294912 303104 0x32090827024209e0421c209082790c82430e0c39c20908327820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3866 : run (boxR T) 60 1376256 393216 65536 131072 294912 303104 0x1070e0832420c9c1079041c3820c908327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3867 : run (boxR T) 60 1507328 393216 65536 131072 294912 303104 0x30e0390c380e70832420c9e08421c30e0390c382790c380e432039c20c903278210870c38240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
