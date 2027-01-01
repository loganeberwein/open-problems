import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3010 : run (boxR T) 60 589824 1245184 65536 65536 196608 204800 0x2090827038301e40e0c1079e03830e42039c301e009c3900e4c0e0c390780e0c39070c383241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3011 : run (boxR T) 60 720896 1179648 65536 131072 196608 204800 0x308241e08241c203902790c1078107024209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3012 : run (boxR T) 60 655360 1441792 131072 131072 196608 204800 0xe03901c0780701e70c07807041e410704209e0409c209038279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
