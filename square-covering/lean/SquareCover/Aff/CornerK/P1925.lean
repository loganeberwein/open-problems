import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5091 : run (boxR T) 60 2031616 720896 65536 65536 393216 401408 0x30e01c07901c0781304e70c380701e40701e04c139e03241c107830e0c390270324e430e09c107041e04c1390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5092 : run (boxR T) 60 1900544 851968 65536 65536 393216 401408 0x701e01c904c107813041e702410701e01c39e0c8130e410701e0409c10279c20c390c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
