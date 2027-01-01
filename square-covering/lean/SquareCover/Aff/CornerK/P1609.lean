import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4267 : run (boxR T) 60 1703936 786432 131072 262144 319488 327680 0x1070e0832420c9c10790c38090704e70c3830e430e0c39e0c381070e430e041c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4268 : run (boxR T) 60 1900544 655360 65536 131072 319488 327680 0x902704e041c383041e41070e0c1079c20c903279032409c07810720c107904c8304e70240c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
