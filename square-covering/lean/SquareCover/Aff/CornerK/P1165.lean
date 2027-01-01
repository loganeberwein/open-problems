import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3116 : run (boxR T) 60 1114112 131072 65536 131072 221184 229376 0x30e0c390420c39c0e0390c0938302039e78090c387030e43024209e021079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3117 : run (boxR T) 60 1245184 131072 65536 131072 221184 229376 0x30e01c390420c39c10830e782090c3827082430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3118 : run (boxR T) 60 1179648 393216 131072 131072 221184 229376 0x209082708240e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3119 : run (boxR T) 60 1376256 131072 65536 131072 221184 229376 0x30e01c0790420c39c10830e782090c3827082430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
