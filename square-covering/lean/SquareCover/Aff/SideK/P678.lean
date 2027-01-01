import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1953 : run (boxR T) 60 1441792 131072 131072 131072 65536 73728 0x104c0e03938130824e70130824e430e0c3930c3830e4e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1954 : run (boxR T) 60 1441792 393216 131072 131072 65536 73728 0xe0c3901c0780701e70c3830e40701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1955 : run (boxR T) 60 1081344 589824 32768 65536 65536 69632 0x7240240c9c9c9004c90727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1956 : run (boxR T) 60 1146880 557056 32768 32768 65536 69632 0x1321304e024c0e0c3939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1957 : run (boxR T) 60 1146880 622592 32768 32768 65536 67584 0x30e0904c1380701e70c0780e42108702409e01c2103879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
