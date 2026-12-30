import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S53

theorem a0 : check frOps (angleData 243289 2500000 28681 180000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 975147 10000000 8599 36000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 122177 1250000 38689 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 489729 5000000 34823 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 61331 625000 6269 36000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 19659 200000 28199 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 984909 10000000 1693 7200000) = true := by decide +kernel
theorem a7 : check frOps (angleData 987143 10000000 38099 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 989153 10000000 34261 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 990961 10000000 30827 180000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 248147 2500000 5549 36000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 198903 2000000 41627 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 124589 1250000 7493 36000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 998689 10000000 33707 180000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 250117 2500000 30337 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 1002069 10000000 27299 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 200793 2000000 40957 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 1006127 10000000 59 288000) = true := by decide +kernel
theorem a18 : check frOps (angleData 1008073 10000000 33181 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 31557 312500 5971 36000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 1011897 10000000 44773 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 50713 500000 8059 36000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 1016387 10000000 36277 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 1018301 10000000 32627 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 1020023 10000000 5873 36000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 1022063 10000000 1763 7200000) = true := by decide +kernel
theorem a26 : check frOps (angleData 1024389 10000000 39661 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 513241 5000000 35687 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 205673 2000000 32101 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 1028373 10000000 35977 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 1028997 10000000 53879 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 1029933 10000000 16181 144000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(243289, 2500000, 28681, 180000000),
   (975147, 10000000, 8599, 36000000),
   (122177, 1250000, 38689, 180000000),
   (489729, 5000000, 34823, 180000000),
   (61331, 625000, 6269, 36000000),
   (19659, 200000, 28199, 180000000),
   (984909, 10000000, 1693, 7200000),
   (987143, 10000000, 38099, 180000000),
   (989153, 10000000, 34261, 180000000),
   (990961, 10000000, 30827, 180000000),
   (248147, 2500000, 5549, 36000000),
   (198903, 2000000, 41627, 180000000),
   (124589, 1250000, 7493, 36000000),
   (998689, 10000000, 33707, 180000000),
   (250117, 2500000, 30337, 180000000),
   (1002069, 10000000, 27299, 180000000),
   (200793, 2000000, 40957, 180000000),
   (1006127, 10000000, 59, 288000),
   (1008073, 10000000, 33181, 180000000),
   (31557, 312500, 5971, 36000000),
   (1011897, 10000000, 44773, 180000000),
   (50713, 500000, 8059, 36000000),
   (1016387, 10000000, 36277, 180000000),
   (1018301, 10000000, 32627, 180000000),
   (1020023, 10000000, 5873, 36000000),
   (1022063, 10000000, 1763, 7200000),
   (1024389, 10000000, 39661, 180000000),
   (513241, 5000000, 35687, 180000000),
   (205673, 2000000, 32101, 180000000),
   (1028373, 10000000, 35977, 720000000),
   (1028997, 10000000, 53879, 720000000),
   (1029933, 10000000, 16181, 144000000)]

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

end SquareCover.Layer.Side.Data.S53
