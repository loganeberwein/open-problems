import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5423 : run (boxR T) 60 393216 786432 131072 262144 434176 442368 0x30e0390c3830e708241c20908278203930c830e4209e43041e0c139e0c3830e430e0c39c30e0c390c078301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5424 : run (boxR T) 60 589824 131072 65536 131072 434176 442368 0x10c3830e70c3830e430e0c39e040e039c0e0390c3830e790c8070e407209c20c39078070e0c0790c8130e70c832420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
