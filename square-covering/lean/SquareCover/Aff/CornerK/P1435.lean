import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3828 : run (boxR T) 60 1245184 2031616 65536 65536 286720 294912 0x90270e0c38304e410720c1079c20c3903279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3829 : run (boxR T) 60 1441792 1703936 131072 131072 286720 294912 0x3041e0c390c107830e70382421c320c39080e781070382421e4210870824209e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
