import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5214 : run (boxR T) 60 1179648 786432 131072 262144 409600 417792 0x2090827024209e0c3830e41070e01c079c20c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5215 : run (boxR T) 60 1376256 655360 65536 131072 409600 417792 0x107041e041c07908410701e01c9c107810827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5216 : run (boxR T) 60 1507328 589824 65536 65536 409600 417792 0x13041e041c210790804e701c078072413041e041c1079e0241c0782107021e4304e04c1079c209041c07810701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
