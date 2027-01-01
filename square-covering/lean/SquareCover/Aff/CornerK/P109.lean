import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p295 : run (boxS T true false) 60 589824 3670016 589824 524288 40960 49152 0x87021e4130e0c39c01c0790c08278302421e7b000e09c0c3830e790c380e4209c320c9382090827084e70070e4320c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p296 : run (boxS T true false) 60 1769472 3670016 589824 524288 40960 49152 0x30e42039c0c390c3830e7b00c390c3830e7030e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
