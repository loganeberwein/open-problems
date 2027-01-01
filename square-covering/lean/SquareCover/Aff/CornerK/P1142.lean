import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3055 : run (boxR T) 60 1835008 1572864 262144 524288 204800 212992 0x1087082409e0421c2107b0421c2090827820908270824209ee0824c209027830ec209027084209e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3056 : run (boxR T) 60 65536 131072 65536 131072 212992 221184 0x107209041c830e70420c39e0841c21079041c8241321c21078130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
