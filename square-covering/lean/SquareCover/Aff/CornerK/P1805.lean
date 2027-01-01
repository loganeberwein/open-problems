import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4774 : run (boxR T) 60 1245184 1703936 65536 131072 360448 368640 0x1070e0c39041c3830e70c8243209e08421c1079041c3830e430e0c9c30e090c82782108704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4775 : run (boxR T) 60 1179648 1966080 131072 131072 360448 368640 0x30e0c90c383270843209e08421c1079041c383241070e0c39c32090c8278210827041e7041c3830e4108701e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
