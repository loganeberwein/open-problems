import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2904 : run (boxR T) 60 720896 851968 65536 65536 180224 188416 0x10c870e090c10783241c209382093084e7080e4209070e04c0939e0c38242130e0c39c3009e01390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2905 : run (boxR T) 60 720896 983040 65536 65536 180224 188416 0x107209041c3827084209e0409c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2906 : run (boxR T) 60 851968 655360 65536 131072 180224 188416 0x9027013830e40e0c39e013813240e0c9c3209087902409c0e0c3903830e780e090827084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
