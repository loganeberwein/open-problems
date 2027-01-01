import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3879 : run (boxR T) 60 1933312 65536 32768 65536 294912 299008 0x3210c3830e70430e0c39e0430e0c39c0c879041c0e0c390782039070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3880 : run (boxR T) 60 1867776 65536 32768 65536 299008 303104 0x10c3830e701e04320c9c0790380e41c30e0c39027830e0c39070c3830e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3881 : run (boxR T) 60 1933312 65536 32768 65536 299008 303104 0x30e0c390380e70c8430e0c39e0c3832430e0c39c10c3830e7904c10781300e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
