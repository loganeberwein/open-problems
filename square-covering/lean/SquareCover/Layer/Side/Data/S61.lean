import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S61

theorem a0 : check frOps (angleData 2899687 10000000 2010169 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 292621 1000000 1809143 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 2937847 10000000 281 5625000) = true := by decide +kernel
theorem a3 : check frOps (angleData 2938471 10000000 421 5625000) = true := by decide +kernel
theorem a4 : check frOps (angleData 2939407 10000000 79 703125) = true := by decide +kernel
theorem a5 : check frOps (angleData 735203 2500000 7589 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 73573 250000 11383 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 1473041 5000000 683 1800000) = true := by decide +kernel
theorem a8 : check frOps (angleData 1475413 5000000 25621 45000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 2957943 10000000 1201 1406250) = true := by decide +kernel
theorem a10 : check frOps (angleData 2968619 10000000 14413 11250000) = true := by decide +kernel
theorem a11 : check frOps (angleData 1492317 5000000 86483 45000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 3008657 10000000 32431 11250000) = true := by decide +kernel
theorem a13 : check frOps (angleData 3036043 10000000 467 180000) = true := by decide +kernel
theorem a14 : check frOps (angleData 1534237 5000000 175129 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 621089 2000000 15761 4500000) = true := by decide +kernel
theorem a16 : check frOps (angleData 1569359 5000000 141847 45000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 396083 1250000 127667 45000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 639123 2000000 28723 11250000) = true := by decide +kernel
theorem a19 : check frOps (angleData 322753 1000000 172343 45000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 64369 200000 797 16000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1609537 5000000 5999 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 3220011 10000000 8993 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 402677 1250000 13487 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 805881 2500000 20241 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 3226687 10000000 30367 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 403929 1250000 45553 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 3238549 10000000 68319 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 129969 400000 102497 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 81631 250000 153743 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 3289263 10000000 369 128000) = true := by decide +kernel
theorem a31 : check frOps (angleData 3316649 10000000 207551 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(2899687, 10000000, 2010169, 720000000),
   (292621, 1000000, 1809143, 720000000),
   (2937847, 10000000, 281, 5625000),
   (2938471, 10000000, 421, 5625000),
   (2939407, 10000000, 79, 703125),
   (735203, 2500000, 7589, 45000000),
   (73573, 250000, 11383, 45000000),
   (1473041, 5000000, 683, 1800000),
   (1475413, 5000000, 25621, 45000000),
   (2957943, 10000000, 1201, 1406250),
   (2968619, 10000000, 14413, 11250000),
   (1492317, 5000000, 86483, 45000000),
   (3008657, 10000000, 32431, 11250000),
   (3036043, 10000000, 467, 180000),
   (1534237, 5000000, 175129, 45000000),
   (621089, 2000000, 15761, 4500000),
   (1569359, 5000000, 141847, 45000000),
   (396083, 1250000, 127667, 45000000),
   (639123, 2000000, 28723, 11250000),
   (322753, 1000000, 172343, 45000000),
   (64369, 200000, 797, 16000000),
   (1609537, 5000000, 5999, 80000000),
   (3220011, 10000000, 8993, 80000000),
   (402677, 1250000, 13487, 80000000),
   (805881, 2500000, 20241, 80000000),
   (3226687, 10000000, 30367, 80000000),
   (403929, 1250000, 45553, 80000000),
   (3238549, 10000000, 68319, 80000000),
   (129969, 400000, 102497, 80000000),
   (81631, 250000, 153743, 80000000),
   (3289263, 10000000, 369, 128000),
   (3316649, 10000000, 207551, 80000000)]

theorem ok : ∀ x ∈ L, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=
  List.forall_mem_cons.2 ⟨a0,
  List.forall_mem_cons.2 ⟨a1,
  List.forall_mem_cons.2 ⟨a2,
  List.forall_mem_cons.2 ⟨a3,
  List.forall_mem_cons.2 ⟨a4,
  List.forall_mem_cons.2 ⟨a5,
  List.forall_mem_cons.2 ⟨a6,
  List.forall_mem_cons.2 ⟨a7,
  List.forall_mem_cons.2 ⟨a8,
  List.forall_mem_cons.2 ⟨a9,
  List.forall_mem_cons.2 ⟨a10,
  List.forall_mem_cons.2 ⟨a11,
  List.forall_mem_cons.2 ⟨a12,
  List.forall_mem_cons.2 ⟨a13,
  List.forall_mem_cons.2 ⟨a14,
  List.forall_mem_cons.2 ⟨a15,
  List.forall_mem_cons.2 ⟨a16,
  List.forall_mem_cons.2 ⟨a17,
  List.forall_mem_cons.2 ⟨a18,
  List.forall_mem_cons.2 ⟨a19,
  List.forall_mem_cons.2 ⟨a20,
  List.forall_mem_cons.2 ⟨a21,
  List.forall_mem_cons.2 ⟨a22,
  List.forall_mem_cons.2 ⟨a23,
  List.forall_mem_cons.2 ⟨a24,
  List.forall_mem_cons.2 ⟨a25,
  List.forall_mem_cons.2 ⟨a26,
  List.forall_mem_cons.2 ⟨a27,
  List.forall_mem_cons.2 ⟨a28,
  List.forall_mem_cons.2 ⟨a29,
  List.forall_mem_cons.2 ⟨a30,
  List.forall_mem_cons.2 ⟨a31,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end SquareCover.Layer.Side.Data.S61
