import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2490 : run (boxR T) 60 1441792 786432 131072 262144 163840 172032 0x30e0c07900e70c07807240e0c09079e0b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2491 : run (boxR T) 60 1835008 524288 262144 524288 163840 172032 0x210870c824209e041c13b08241c0e0393830ee0c830ec20c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2492 : run (boxR T) 60 262144 1572864 262144 524288 163840 172032 0x20b08e0c8090870ec01e0c2090827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
