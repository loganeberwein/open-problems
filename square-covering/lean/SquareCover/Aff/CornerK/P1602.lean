import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4251 : run (boxR T) 60 1638400 131072 65536 131072 319488 327680 0x10701e04209c10790c3832430e0c39c10c3830e78072090c3810704e70430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4252 : run (boxR T) 60 1769472 65536 65536 65536 319488 327680 0x30e0c1390830e70c381304e4209e04c1382090708241e430e0c39c10701e041c0790c138304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
