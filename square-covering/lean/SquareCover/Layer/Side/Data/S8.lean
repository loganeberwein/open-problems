import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S8

theorem a0 : check frOps (angleData 228301 10000000 511 36000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 57109 2500000 461 36000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 228557 10000000 2051 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 45733 2000000 1837 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 228793 10000000 2771 180000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 228939 10000000 497 36000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 22907 1000000 2231 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 57297 2500000 2017 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 114647 5000000 1799 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 11471 500000 2737 180000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 57391 2500000 2447 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 229693 10000000 2197 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 229809 10000000 1979 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 229913 10000000 353 36000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 57509 2500000 2663 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 230177 10000000 2413 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 7197 312500 2159 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 115209 5000000 389 36000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 230553 10000000 583 36000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 230707 10000000 2629 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 46169 2000000 2339 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 230969 10000000 17 1440000) = true := by decide +kernel
theorem a22 : check frOps (angleData 231081 10000000 1907 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 231213 10000000 569 36000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 231363 10000000 511 36000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 115749 5000000 461 36000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 11581 500000 2087 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 23173 1000000 1873 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 11593 500000 2807 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 29001 1250000 2521 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 232141 10000000 2267 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 11613 500000 2017 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(228301, 10000000, 511, 36000000),
   (57109, 2500000, 461, 36000000),
   (228557, 10000000, 2051, 180000000),
   (45733, 2000000, 1837, 180000000),
   (228793, 10000000, 2771, 180000000),
   (228939, 10000000, 497, 36000000),
   (22907, 1000000, 2231, 180000000),
   (57297, 2500000, 2017, 180000000),
   (114647, 5000000, 1799, 180000000),
   (11471, 500000, 2737, 180000000),
   (57391, 2500000, 2447, 180000000),
   (229693, 10000000, 2197, 180000000),
   (229809, 10000000, 1979, 180000000),
   (229913, 10000000, 353, 36000000),
   (57509, 2500000, 2663, 180000000),
   (230177, 10000000, 2413, 180000000),
   (7197, 312500, 2159, 180000000),
   (115209, 5000000, 389, 36000000),
   (230553, 10000000, 583, 36000000),
   (230707, 10000000, 2629, 180000000),
   (46169, 2000000, 2339, 180000000),
   (230969, 10000000, 17, 1440000),
   (231081, 10000000, 1907, 180000000),
   (231213, 10000000, 569, 36000000),
   (231363, 10000000, 511, 36000000),
   (115749, 5000000, 461, 36000000),
   (11581, 500000, 2087, 180000000),
   (23173, 1000000, 1873, 180000000),
   (11593, 500000, 2807, 180000000),
   (29001, 1250000, 2521, 180000000),
   (232141, 10000000, 2267, 180000000),
   (11613, 500000, 2017, 180000000)]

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

end SquareCover.Layer.Side.Data.S8
