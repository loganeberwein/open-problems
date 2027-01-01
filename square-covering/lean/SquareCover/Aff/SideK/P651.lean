import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1874 : run (boxS T true true) 60 6782976 9142272 294912 294912 49152 57344 0x2010790078272041c8410721c9010780724041e041c9c81321327041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1875 : run (boxS T true true) 60 7667712 5898240 589824 1179648 49152 57344 0xe007b041c09082781027082421ee0c107807041ec0902708421e0801e4201079c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1876 : run (boxS T true true) 60 8404992 5013504 147456 294912 49152 57344 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
