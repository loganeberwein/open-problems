import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1929 : run (boxR T) 60 393216 393216 131072 131072 65536 73728 0x130c381304e4209e030e4c024e0c209079080e790c1380241e704c1383204c907041e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1930 : run (boxR T) 60 131072 655360 131072 131072 65536 73728 0x30e01c079041c1078107041e701c07807041e41070087801e40824209e020908279e041c2102090827804209e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1931 : run (boxR T) 60 131072 917504 131072 131072 65536 73728 0x4c1390830e70c381304e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
