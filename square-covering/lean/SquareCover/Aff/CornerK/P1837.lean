import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4855 : run (boxR T) 60 1507328 1114112 65536 65536 372736 376832 0x2108270824209e021c210879041c381304e708241c107820907024e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4856 : run (boxR T) 60 1507328 1245184 65536 65536 368640 372736 0x30e0c390c13830e701c07807041e410704209e0c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4857 : run (boxR T) 60 1507328 1245184 65536 65536 372736 376832 0xe0c390c08780701e70c027830e4209082702409e042039c2090830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
