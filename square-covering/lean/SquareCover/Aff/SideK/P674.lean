import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1940 : run (boxR T) 60 983040 131072 65536 131072 65536 73728 0x1304e041c139030e0c39c0c3830e7810c3830e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1941 : run (boxR T) 60 917504 393216 131072 131072 65536 73728 0x130241e041c20907901381304e70810704e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1942 : run (boxR T) 60 589824 589824 65536 65536 65536 69632 0x10701c209082780824209e4210870824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1943 : run (boxR T) 60 589824 589824 65536 65536 69632 73728 0x421e102107870824209c82090827082409e42090720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
