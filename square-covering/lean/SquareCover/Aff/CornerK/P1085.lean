import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2907 : run (boxR T) 60 983040 655360 65536 131072 180224 188416 0x3041e0c0902790c3830241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2908 : run (boxR T) 60 851968 851968 65536 65536 180224 184320 0x830e7043209e041c139024c0e0c3907804e024c39070c383241e70c383241070e0c930824e08324c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2909 : run (boxR T) 60 851968 851968 65536 65536 184320 188416 0x304e041c080e790804e7009c03832780c383270e41300e41e08024e41c130e0c939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
