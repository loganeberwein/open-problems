import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S52

theorem a0 : check frOps (angleData 915883 10000000 39013 180000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 458971 5000000 35111 180000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 183959 2000000 31597 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 921463 10000000 28451 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 230741 2500000 5117 36000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 924741 10000000 38387 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 926767 10000000 34549 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 92859 1000000 31079 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 930231 10000000 27997 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 232927 2500000 1007 7200000) = true := by decide +kernel
theorem a10 : check frOps (angleData 933457 10000000 37789 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 935451 10000000 6799 36000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 187449 2000000 30589 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 938859 10000000 5503 36000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 940311 10000000 24757 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 942031 10000000 37163 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 117999 1250000 33433 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 945757 10000000 30107 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 473673 5000000 27097 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 949227 10000000 40619 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 951371 10000000 7313 36000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 953301 10000000 6583 36000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 477519 5000000 29617 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 956601 10000000 26651 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 239613 2500000 7997 36000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 480281 5000000 1439 7200000) = true := by decide +kernel
theorem a26 : check frOps (angleData 962461 10000000 32389 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 96417 1000000 5827 36000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 241427 2500000 26233 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 967529 10000000 39323 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 193921 2000000 35413 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 485737 5000000 31871 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(915883, 10000000, 39013, 180000000),
   (458971, 5000000, 35111, 180000000),
   (183959, 2000000, 31597, 180000000),
   (921463, 10000000, 28451, 180000000),
   (230741, 2500000, 5117, 36000000),
   (924741, 10000000, 38387, 180000000),
   (926767, 10000000, 34549, 180000000),
   (92859, 1000000, 31079, 180000000),
   (930231, 10000000, 27997, 180000000),
   (232927, 2500000, 1007, 7200000),
   (933457, 10000000, 37789, 180000000),
   (935451, 10000000, 6799, 36000000),
   (187449, 2000000, 30589, 180000000),
   (938859, 10000000, 5503, 36000000),
   (940311, 10000000, 24757, 180000000),
   (942031, 10000000, 37163, 180000000),
   (117999, 1250000, 33433, 180000000),
   (945757, 10000000, 30107, 180000000),
   (473673, 5000000, 27097, 180000000),
   (949227, 10000000, 40619, 180000000),
   (951371, 10000000, 7313, 36000000),
   (953301, 10000000, 6583, 36000000),
   (477519, 5000000, 29617, 180000000),
   (956601, 10000000, 26651, 180000000),
   (239613, 2500000, 7997, 36000000),
   (480281, 5000000, 1439, 7200000),
   (962461, 10000000, 32389, 180000000),
   (96417, 1000000, 5827, 36000000),
   (241427, 2500000, 26233, 180000000),
   (967529, 10000000, 39323, 180000000),
   (193921, 2000000, 35413, 180000000),
   (485737, 5000000, 31871, 180000000)]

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

end SquareCover.Layer.Side.Data.S52
