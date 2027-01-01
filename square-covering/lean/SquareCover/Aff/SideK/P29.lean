import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p96 : run (boxS T true false) 60 2654208 1572864 294912 524288 57344 65536 0x320c90c832704e00209e039c209021c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p97 : run (boxS T true false) 60 3244032 1572864 294912 524288 57344 65536 0x30e0c39e00e039c2090827803870824209e430e0c39032720c3830e4320c9c20939c320c907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p98 : run (boxS T true false) 60 4128768 1572864 589824 524288 57344 65536 0x30e00701e1c01c08787b08021c087870038700780e420930e08409c39e00209c3808270e79ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
