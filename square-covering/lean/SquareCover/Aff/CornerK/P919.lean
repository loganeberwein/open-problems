import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2460 : run (boxR T) 60 1966080 393216 131072 131072 122880 131072 0x302409e02409c041e041c9038132790c107810c8327038421e703813240e0c9c2107821070e420c90827041e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2461 : run (boxR T) 60 1638400 655360 65536 131072 122880 131072 0xc383241c321027808270209e7030e01c079e0080e7021e1c0790c20c3938304e04c139304c381304e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2462 : run (boxR T) 60 1769472 589824 65536 65536 122880 131072 0x1070e0c0e04c13939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
