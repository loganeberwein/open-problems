import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4477 : run (boxR T) 60 589824 1703936 65536 131072 335872 344064 0x10704e0824c1390c3830e704c13830e430e0c39e041c381304e4320c9c30e0c39082790824209c20908782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4478 : run (boxR T) 60 720896 1638400 65536 65536 335872 344064 0x30e0c39083270824209e0c3830e420c39c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
