import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1719 : run (boxS T true true) 60 7962624 5013504 294912 294912 24576 32768 0x2041c02790810702409e702409c2138041e01c90810727041e420908041e701e08107242041c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1720 : run (boxS T true true) 60 7962624 5603328 294912 294912 24576 32768 0x20c9080727041c2090878201390827041e4102708421e08240e09c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1721 : run (boxS T true true) 60 7372800 6488064 294912 589824 24576 32768 0x107041e0240c39c09030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
