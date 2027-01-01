import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5020 : run (boxR T) 60 851968 1179648 65536 131072 385024 393216 0x90827041e08421c10790830e40e0c39c210c3830e7832090c380701e70430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5021 : run (boxR T) 60 983040 1179648 65536 131072 385024 393216 0x209082704209e08420c39c0908279041c20c390780e0c390270c3830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5022 : run (boxR T) 60 851968 1441792 65536 131072 385024 393216 0x20c39080e70c824209e0c8243209c107902409c21087821087041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
