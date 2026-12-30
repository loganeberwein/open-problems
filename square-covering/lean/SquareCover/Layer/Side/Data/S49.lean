import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S49

theorem a0 : check frOps (angleData 387617 5000000 8567 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 194143 2500000 12841 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 778097 10000000 11559 80000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 779469 10000000 10393 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 780703 10000000 9351 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 390907 5000000 337 3200000) = true := by decide +kernel
theorem a6 : check frOps (angleData 78313 1000000 12631 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 78463 1000000 11369 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 39299 500000 10231 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 157439 2000000 9209 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 12317 156250 8279 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 394791 5000000 497 3200000) = true := by decide +kernel
theorem a12 : check frOps (angleData 395529 5000000 11191 80000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 396193 5000000 10057 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 793581 10000000 9063 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 794997 10000000 13593 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 796611 10000000 12231 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 798063 10000000 11001 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 799369 10000000 1979 16000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 25017 312500 1781 16000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 50121 625000 13367 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 803523 10000000 481 3200000) = true := by decide +kernel
theorem a22 : check frOps (angleData 804951 10000000 10823 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 201559 2500000 9737 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 25231 312500 8759 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 808761 10000000 2629 16000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 405161 5000000 11831 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 811727 10000000 10649 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 812991 10000000 383 3200000) = true := by decide +kernel
theorem a29 : check frOps (angleData 101811 1250000 14377 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 163239 2000000 2587 16000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 817731 10000000 11641 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(387617, 5000000, 8567, 80000000),
   (194143, 2500000, 12841, 80000000),
   (778097, 10000000, 11559, 80000000),
   (779469, 10000000, 10393, 80000000),
   (780703, 10000000, 9351, 80000000),
   (390907, 5000000, 337, 3200000),
   (78313, 1000000, 12631, 80000000),
   (78463, 1000000, 11369, 80000000),
   (39299, 500000, 10231, 80000000),
   (157439, 2000000, 9209, 80000000),
   (12317, 156250, 8279, 80000000),
   (394791, 5000000, 497, 3200000),
   (395529, 5000000, 11191, 80000000),
   (396193, 5000000, 10057, 80000000),
   (793581, 10000000, 9063, 80000000),
   (794997, 10000000, 13593, 80000000),
   (796611, 10000000, 12231, 80000000),
   (798063, 10000000, 11001, 80000000),
   (799369, 10000000, 1979, 16000000),
   (25017, 312500, 1781, 16000000),
   (50121, 625000, 13367, 80000000),
   (803523, 10000000, 481, 3200000),
   (804951, 10000000, 10823, 80000000),
   (201559, 2500000, 9737, 80000000),
   (25231, 312500, 8759, 80000000),
   (808761, 10000000, 2629, 16000000),
   (405161, 5000000, 11831, 80000000),
   (811727, 10000000, 10649, 80000000),
   (812991, 10000000, 383, 3200000),
   (101811, 1250000, 14377, 80000000),
   (163239, 2000000, 2587, 16000000),
   (817731, 10000000, 11641, 80000000)]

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

end SquareCover.Layer.Side.Data.S49
