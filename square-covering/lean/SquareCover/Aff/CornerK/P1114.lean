import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2986 : run (boxR T) 60 655360 262144 131072 262144 196608 204800 0xc3907024e04c10790c3830e704c039078090703841e4304e041c1079e0830e40e039c30e041c10790c107810708421e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2987 : run (boxR T) 60 917504 131072 131072 131072 196608 204800 0x870c380e4209e020908279082421c209381070824e70c80932409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2988 : run (boxR T) 60 851968 327680 65536 65536 196608 204800 0x1070824e0c13904c832704e0c3830e4320c9c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
