import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3260 : run (boxR T) 60 1310720 1835008 262144 262144 237568 245760 0x10827041e03824209c30e090380e7b01c107830e0c390c3830e708430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3261 : run (boxR T) 60 1835008 1572864 262144 524288 237568 245760 0x30e0c90c3830e70c82421e04c13b084209c108781308241ee0c38107041ec304e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3262 : run (boxR T) 60 131072 131072 131072 131072 245760 253952 0x20c39083270830e409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
