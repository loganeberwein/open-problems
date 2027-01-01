import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3904 : run (boxR T) 60 65536 1769472 65536 65536 294912 299008 0x30e0c390c08278304209e7041c209080e781082708240e039e4209080e7083241e0824209c321079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3905 : run (boxR T) 60 65536 1769472 65536 65536 299008 303104 0x30e0c390c38301e701c1082780704209e4108270824209e0824209c0e0390c879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
