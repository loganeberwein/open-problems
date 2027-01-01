import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1810 : run (boxS T true true) 60 7372800 8552448 294912 294912 32768 40960 0x30804e40e0c9e082420139c10721041c8790c090780907084e70c3841e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1811 : run (boxS T true true) 60 7372800 9142272 294912 294912 32768 40960 0x24209e02409c20908107279020908041e7809082708132421e708421c84321321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1812 : run (boxS T true true) 60 7962624 8847360 294912 589824 32768 40960 0x107041e0c3841c30e107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
