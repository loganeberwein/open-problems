import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1920 : run (boxR T) 60 425984 1245184 32768 65536 65536 69632 0x32041c90c81072720409c804e40902720421c39c9010724c8090272084209c3902409c820908270e727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1921 : run (boxR T) 60 491520 1245184 32768 65536 65536 69632 0x210827840824209e00879e100824209e02108279040e1c209082780824209e78040421e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1922 : run (boxR T) 60 425984 1245184 32768 65536 69632 73728 0x104c87 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
