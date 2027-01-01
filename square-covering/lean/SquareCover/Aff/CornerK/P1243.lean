import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3321 : run (boxR T) 60 393216 1703936 131072 131072 245760 253952 0x30e0c10790409c1087830409e7041c108278070421e420908270078041e407041e041c1079e0421c01e03901c138304e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3322 : run (boxR T) 60 393216 1966080 131072 131072 245760 253952 0x130e0c10790c383041e70c3830e43041e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
