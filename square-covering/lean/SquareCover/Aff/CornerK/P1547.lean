import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4109 : run (boxR T) 60 983040 393216 65536 131072 311296 319488 0x108270824209e041c2090827908241c30e0c3903830e782090380e70c380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4110 : run (boxR T) 60 589824 589824 65536 65536 311296 319488 0x130e04c390c3830e704c138304e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
