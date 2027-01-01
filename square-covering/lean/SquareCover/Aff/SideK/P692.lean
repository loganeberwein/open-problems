import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1997 : run (boxR T) 60 458752 1507328 65536 65536 65536 73728 0x8421e102090827801e7041c820908272410720824209c9e041c210827041e00902790824209c138108702409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1998 : run (boxR T) 60 131072 1835008 131072 262144 65536 73728 0x320c901c810727041e041c810724107204209c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1999 : run (boxR T) 60 327680 1703936 65536 131072 65536 73728 0x8324209c902090827827 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
