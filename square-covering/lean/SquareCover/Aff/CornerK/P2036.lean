import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5373 : run (boxR T) 60 1703936 655360 131072 131072 425984 434176 0x13041e041c090790c38304e708241c20908278209082703804e4209e4107041e041c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5374 : run (boxR T) 60 1638400 851968 65536 65536 425984 434176 0xe0c139082704c07810701e404e04c1079e0c10781301e40e0139c07209041c107810701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5375 : run (boxR T) 60 1638400 983040 65536 65536 425984 434176 0x10c381301e701e040721c079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
