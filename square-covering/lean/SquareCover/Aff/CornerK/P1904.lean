import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5033 : run (boxR T) 60 983040 1900544 65536 65536 385024 393216 0x20390827038304e40e0c39e0c3807041e430e0c1079c10702409e082409c210879041c10780902708421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5034 : run (boxR T) 60 983040 2031616 65536 65536 385024 389120 0x30e0c10790c383041e7041c0902780902708421e410702409e08242039c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5035 : run (boxR T) 60 983040 2031616 65536 65536 389120 393216 0x20390c380e70c383041e430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
