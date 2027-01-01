import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3225 : run (boxR T) 60 1179648 131072 131072 131072 237568 245760 0x30e024c09390c3830e70c38093024e430824209e0c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3226 : run (boxR T) 60 1179648 393216 131072 131072 237568 245760 0x701e0c90c38409c30e1027810c387030e1e701c380e43210270841e030e1c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3227 : run (boxR T) 60 1441792 131072 131072 131072 237568 245760 0x30e024c09390830e70c38093024e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
