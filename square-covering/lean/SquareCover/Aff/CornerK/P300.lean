import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p821 : run (boxS T true false) 60 7667712 2621440 589824 524288 32768 40960 0x20c908327041e0832420c9c107b0380e42039c30e0c390c3830e780902703830e42039ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p822 : run (boxS T true false) 60 8552448 2621440 294912 524288 32768 40960 0x30e041c10790c38107041e70c3830e430e0c39e0c38107041e430e041c1079c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
