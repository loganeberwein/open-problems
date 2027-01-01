import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4892 : run (boxR T) 60 1179648 131072 131072 131072 376832 385024 0x8270e021c3904c209078209070824209e70c383041e408270421e040e09c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4893 : run (boxR T) 60 1179648 393216 131072 131072 376832 385024 0x30e0c390c3830e70c3813041e430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4894 : run (boxR T) 60 1441792 131072 131072 131072 376832 385024 0x3024e04c209390c3830e708241c2090827820908270209e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
