import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3857 : run (boxR T) 60 720896 720896 65536 65536 294912 303104 0xe0390c3830e70c3830e407041e01c1079e0380e430e0c39c30e0c390c138304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3858 : run (boxR T) 60 589824 851968 65536 65536 294912 303104 0x30e0c07904c1082783041e70c3830e40930e0824c39e0c3830e43041e0c39c070e01c39084c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3859 : run (boxR T) 60 589824 983040 65536 65536 294912 303104 0x10827082430e0c39e04209c20903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
