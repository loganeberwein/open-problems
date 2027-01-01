import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5104 : run (boxR T) 60 589824 1703936 65536 131072 393216 401408 0x32090870c38241e041c3908421c138130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5105 : run (boxR T) 60 720896 1703936 65536 131072 393216 401408 0x20c39080e70c3830e430e0c9e0c3830e430e0c9c32090879080e409c0e0c908327830e0c90c3832708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
