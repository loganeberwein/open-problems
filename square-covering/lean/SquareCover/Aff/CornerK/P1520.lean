import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4040 : run (boxR T) 60 196608 1900544 65536 65536 303104 311296 0x1070e041c1390c38130e70c3830e430e0c39e041c138107041e4130e041c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4041 : run (boxR T) 60 196608 2031616 65536 65536 303104 307200 0x30e0c390c830e70c83241e0380e430e0c39c30e0c390327903241c1078320c907041e7041c1078107041e41070e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
