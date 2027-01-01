import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4518 : run (boxR T) 60 589824 393216 65536 131072 344064 352256 0x10701e0841c0790c3830e70c3830e430e0c39e041c1381304e430e0c39c30e0c390c3830e7904c20393803930824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4519 : run (boxR T) 60 720896 393216 65536 131072 344064 352256 0xe039080e704c20907813082421e4320c9e038301e40e0c39c10708241e041c209390c38130e790824c138209304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
