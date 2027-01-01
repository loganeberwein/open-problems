import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2949 : run (boxR T) 60 589824 851968 65536 65536 188416 196608 0x103832704321e0c3900e4c04e0938320930824e70c84209304e04c39e0c84209304e04c39c10c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2950 : run (boxR T) 60 589824 983040 65536 65536 188416 196608 0x1070841e0421c0790409c1078210870e70c8243209e0c3824320c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
