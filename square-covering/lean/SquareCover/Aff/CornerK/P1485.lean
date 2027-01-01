import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3948 : run (boxR T) 60 1507328 1900544 65536 65536 294912 303104 0x30e0390c380e70c8130e420c9e0382421c3041e0c390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3949 : run (boxR T) 60 1507328 2031616 65536 65536 294912 299008 0x130421e0c0790380e70209c108278070e40e0930c82409e084c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3950 : run (boxR T) 60 1507328 2031616 65536 65536 299008 303104 0x32090870824209e084c20903827904c138304e7041c3810832701e430e041c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
