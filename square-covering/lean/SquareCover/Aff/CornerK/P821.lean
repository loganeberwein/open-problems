import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2189 : run (boxR T) 60 393216 1703936 131072 131072 90112 98304 0x10c38270209082780824209e40270c832409e030e039c2090c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2190 : run (boxR T) 60 393216 1966080 131072 131072 90112 98304 0xc832420c9c900c9327008278240824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2191 : run (boxR T) 60 655360 1179648 131072 131072 90112 98304 0x30e0139009c078301e7021e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
