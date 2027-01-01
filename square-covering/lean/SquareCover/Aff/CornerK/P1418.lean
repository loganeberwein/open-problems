import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3785 : run (boxR T) 60 65536 1769472 65536 65536 290816 294912 0x30e0c0790c09082780270824209e704209c0e0390c8327820908270380e4321e420390832704e08241c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3786 : run (boxR T) 60 196608 1638400 65536 65536 286720 290816 0x30e0c390c3830e70c0827830824209e40908270824209e0824209c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
