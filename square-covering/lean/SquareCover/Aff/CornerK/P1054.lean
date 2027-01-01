import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2819 : run (boxR T) 60 1441792 786432 131072 262144 163840 172032 0x21070841e01c02790c381304e70409c0878070e413024e00e4c0e0c07900e79e082409c2039080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2820 : run (boxR T) 60 1835008 262144 262144 262144 163840 172032 0x130e04c2107b041c10782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2821 : run (boxR T) 60 1835008 786432 262144 262144 163840 172032 0x30e09082704c38324209e08421c13b0c3830e41c3041e0c107903827810870824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
