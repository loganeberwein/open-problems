import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3868 : run (boxR T) 60 1179648 786432 131072 262144 294912 303104 0x20c9083270824209e083240e0c39c30e0390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3869 : run (boxR T) 60 1376256 655360 65536 131072 294912 303104 0x1070e0832420c9c1079041c3820c908327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3870 : run (boxR T) 60 1507328 655360 65536 131072 294912 303104 0x30e0c390c3830e70832420c9e08421c30e0390c380e790c3830e430e0c39c20c9083278210870c380e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
