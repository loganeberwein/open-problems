import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4577 : run (boxR T) 60 1507328 1179648 65536 131072 344064 352256 0x32090c38270824209e08421c10790c3832430e0c9c32090c8278209082708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4578 : run (boxR T) 60 1441792 1441792 131072 131072 344064 352256 0x21087041e041c0790824209c210878107041e7041c107830e4107041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4579 : run (boxR T) 60 1114112 1703936 65536 131072 344064 352256 0x102704209e02430e09c0390c382790380e430e09c30e0c390c38278210708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
