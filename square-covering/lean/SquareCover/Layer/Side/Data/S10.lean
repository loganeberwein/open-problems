import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S10

theorem a0 : check frOps (angleData 236679 10000000 439 36000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 118397 5000000 389 36000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 23693 1000000 2951 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 118543 5000000 533 36000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 118613 5000000 19 1440000) = true := by decide +kernel
theorem a5 : check frOps (angleData 237351 10000000 17 1440000) = true := by decide +kernel
theorem a6 : check frOps (angleData 29683 1250000 1943 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 118799 5000000 2881 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 951 40000 2591 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 237887 10000000 2341 180000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 23801 1000000 2087 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 59539 2500000 3169 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 238323 10000000 2843 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 238473 10000000 2557 180000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 14913 625000 2303 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 238729 10000000 2053 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 29859 1250000 619 36000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 47807 2000000 2773 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 119591 5000000 2519 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 119657 5000000 2233 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 29929 1250000 403 36000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 59893 2500000 121 7200000) = true := by decide +kernel
theorem a22 : check frOps (angleData 59933 2500000 547 36000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 59969 2500000 2449 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 48001 2000000 439 36000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 240121 10000000 1981 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 240259 10000000 2987 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 7513 312500 533 36000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 240557 10000000 2411 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 60171 2500000 2161 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 120399 5000000 1943 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 240933 10000000 2917 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(236679, 10000000, 439, 36000000),
   (118397, 5000000, 389, 36000000),
   (23693, 1000000, 2951, 180000000),
   (118543, 5000000, 533, 36000000),
   (118613, 5000000, 19, 1440000),
   (237351, 10000000, 17, 1440000),
   (29683, 1250000, 1943, 180000000),
   (118799, 5000000, 2881, 180000000),
   (951, 40000, 2591, 180000000),
   (237887, 10000000, 2341, 180000000),
   (23801, 1000000, 2087, 180000000),
   (59539, 2500000, 3169, 180000000),
   (238323, 10000000, 2843, 180000000),
   (238473, 10000000, 2557, 180000000),
   (14913, 625000, 2303, 180000000),
   (238729, 10000000, 2053, 180000000),
   (29859, 1250000, 619, 36000000),
   (47807, 2000000, 2773, 180000000),
   (119591, 5000000, 2519, 180000000),
   (119657, 5000000, 2233, 180000000),
   (29929, 1250000, 403, 36000000),
   (59893, 2500000, 121, 7200000),
   (59933, 2500000, 547, 36000000),
   (59969, 2500000, 2449, 180000000),
   (48001, 2000000, 439, 36000000),
   (240121, 10000000, 1981, 180000000),
   (240259, 10000000, 2987, 180000000),
   (7513, 312500, 533, 36000000),
   (240557, 10000000, 2411, 180000000),
   (60171, 2500000, 2161, 180000000),
   (120399, 5000000, 1943, 180000000),
   (240933, 10000000, 2917, 180000000)]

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

end SquareCover.Layer.Side.Data.S10
