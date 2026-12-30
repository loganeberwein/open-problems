import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S13

theorem a0 : check frOps (angleData 10017 400000 2267 180000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 250583 10000000 3421 180000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 250763 10000000 3059 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 10037 400000 2773 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 251071 10000000 2483 180000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 125601 5000000 2233 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 251357 10000000 3347 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 125767 5000000 121 7200000) = true := by decide +kernel
theorem a8 : check frOps (angleData 251693 10000000 2699 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 62959 2500000 2449 180000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 50393 2000000 439 36000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 252117 10000000 3277 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 25229 1000000 2951 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 126223 5000000 533 36000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 126293 5000000 19 1440000) = true := by decide +kernel
theorem a15 : check frOps (angleData 31589 1250000 2161 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 126431 5000000 3239 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 31629 1250000 2881 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 1978 78125 2591 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 253321 10000000 2341 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 63371 2500000 3527 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 25367 1000000 3169 180000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 253837 10000000 2843 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 253987 10000000 2557 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 127061 5000000 2303 180000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 127141 5000000 3457 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 1988 78125 619 36000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 254627 10000000 2773 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 127387 5000000 2519 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 127453 5000000 2233 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 127531 5000000 3383 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 6381 250000 121 7200000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(10017, 400000, 2267, 180000000),
   (250583, 10000000, 3421, 180000000),
   (250763, 10000000, 3059, 180000000),
   (10037, 400000, 2773, 180000000),
   (251071, 10000000, 2483, 180000000),
   (125601, 5000000, 2233, 180000000),
   (251357, 10000000, 3347, 180000000),
   (125767, 5000000, 121, 7200000),
   (251693, 10000000, 2699, 180000000),
   (62959, 2500000, 2449, 180000000),
   (50393, 2000000, 439, 36000000),
   (252117, 10000000, 3277, 180000000),
   (25229, 1000000, 2951, 180000000),
   (126223, 5000000, 533, 36000000),
   (126293, 5000000, 19, 1440000),
   (31589, 1250000, 2161, 180000000),
   (126431, 5000000, 3239, 180000000),
   (31629, 1250000, 2881, 180000000),
   (1978, 78125, 2591, 180000000),
   (253321, 10000000, 2341, 180000000),
   (63371, 2500000, 3527, 180000000),
   (25367, 1000000, 3169, 180000000),
   (253837, 10000000, 2843, 180000000),
   (253987, 10000000, 2557, 180000000),
   (127061, 5000000, 2303, 180000000),
   (127141, 5000000, 3457, 180000000),
   (1988, 78125, 619, 36000000),
   (254627, 10000000, 2773, 180000000),
   (127387, 5000000, 2519, 180000000),
   (127453, 5000000, 2233, 180000000),
   (127531, 5000000, 3383, 180000000),
   (6381, 250000, 121, 7200000)]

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

end SquareCover.Layer.Side.Data.S13
