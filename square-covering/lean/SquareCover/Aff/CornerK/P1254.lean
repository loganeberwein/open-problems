import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3351 : run (boxR T) 60 720896 589824 65536 65536 258048 262144 0x20c3908270e0c3804e420c9c320c939082093270c8304e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3352 : run (boxR T) 60 720896 720896 65536 65536 253952 258048 0x4209e01087904209c2090c8278107082421e70824209c209082782090870824209e420908270e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3353 : run (boxR T) 60 688128 720896 32768 65536 258048 262144 0x30e0c390c830e70324e0380e4320c9c20902790324c382090701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
