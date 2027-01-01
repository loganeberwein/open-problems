import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1614 : run (boxS T true true) 60 7667712 4128768 589824 589824 32768 40960 0xe007908270078070421e4041e041c1079e0241c041e0c903827b0c82404c139c2104c38130e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1615 : run (boxS T true true) 60 8847360 2949120 589824 589824 32768 40960 0x107041e041c107b08421c107821087041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1616 : run (boxS T true true) 60 8552448 3833856 294912 294912 32768 40960 0x107041e041c10790c38304e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
