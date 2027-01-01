import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1653 : run (boxS T true true) 60 8552448 589824 294912 589824 57344 65536 0x107041e0c8324c138209304e41c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1654 : run (boxS T true true) 60 9142272 589824 294912 589824 57344 65536 0x1030e09c0c382780701e7040c3827030e1e1e00c393830e0930c3824e41c0e0c3930c3830e4e0c3824c30e093907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1655 : run (boxS T true true) 60 8847360 1769472 589824 589824 57344 65536 0x107041e0c3830e4039c30e0c39030e7b041c107830e0c39030e704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
