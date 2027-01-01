import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4384 : run (boxR T) 60 327680 2031616 65536 65536 331776 335872 0x30e0241c07901c0781304e70c3830e4070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4385 : run (boxR T) 60 458752 1900544 65536 65536 327680 335872 0x2090704e0841c1390c3830e704c3830e430e0c39e041c138210708241e4130e041c39c30e024c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
