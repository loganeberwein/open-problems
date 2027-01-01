import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3953 : run (boxR T) 60 1769472 1441792 65536 131072 294912 303104 0x30e0c390830e70c3830e420c9e0c382430e0c39c30e090c38327904c13820c390270830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3954 : run (boxR T) 60 1966080 1179648 131072 131072 294912 303104 0x30e0c1390c3830e70c381304e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3955 : run (boxR T) 60 1900544 1441792 65536 131072 294912 303104 0x30e0c390830e70c3830e420c39e0382430e0c39c30e090c3830e79041c093820c390270830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
