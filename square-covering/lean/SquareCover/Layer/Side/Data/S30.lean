import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S30

theorem a0 : check frOps (angleData 372599 10000000 23497 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 372909 10000000 21143 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 93297 2500000 19033 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 373519 10000000 28631 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 46737 1250000 25657 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 74847 2000000 23159 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 18727 500000 20761 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 187407 5000000 3739 144000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 375139 10000000 5621 144000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 375509 10000000 1007 28800000) = true := by decide +kernel
theorem a10 : check frOps (angleData 375841 10000000 22633 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 18807 500000 20423 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 75299 2000000 30697 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 3769 100000 27623 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 23579 625000 24793 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 377591 10000000 4459 144000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 75577 2000000 20041 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 378233 10000000 30071 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 37863 1000000 27097 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 378987 10000000 24311 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 94827 2500000 21913 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 379597 10000000 19703 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 379939 10000000 5909 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 380329 10000000 5323 144000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 9517 250000 23929 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 95249 2500000 863 28800000) = true := by decide +kernel
theorem a26 : check frOps (angleData 2383 62500 19321 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 23851 625000 29063 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 381999 10000000 26089 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 382343 10000000 23447 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 382653 10000000 21193 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 19151 500000 6331 144000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(372599, 10000000, 23497, 720000000),
   (372909, 10000000, 21143, 720000000),
   (93297, 2500000, 19033, 720000000),
   (373519, 10000000, 28631, 720000000),
   (46737, 1250000, 25657, 720000000),
   (74847, 2000000, 23159, 720000000),
   (18727, 500000, 20761, 720000000),
   (187407, 5000000, 3739, 144000000),
   (375139, 10000000, 5621, 144000000),
   (375509, 10000000, 1007, 28800000),
   (375841, 10000000, 22633, 720000000),
   (18807, 500000, 20423, 720000000),
   (75299, 2000000, 30697, 720000000),
   (3769, 100000, 27623, 720000000),
   (23579, 625000, 24793, 720000000),
   (377591, 10000000, 4459, 144000000),
   (75577, 2000000, 20041, 720000000),
   (378233, 10000000, 30071, 720000000),
   (37863, 1000000, 27097, 720000000),
   (378987, 10000000, 24311, 720000000),
   (94827, 2500000, 21913, 720000000),
   (379597, 10000000, 19703, 720000000),
   (379939, 10000000, 5909, 144000000),
   (380329, 10000000, 5323, 144000000),
   (9517, 250000, 23929, 720000000),
   (95249, 2500000, 863, 28800000),
   (2383, 62500, 19321, 720000000),
   (23851, 625000, 29063, 720000000),
   (381999, 10000000, 26089, 720000000),
   (382343, 10000000, 23447, 720000000),
   (382653, 10000000, 21193, 720000000),
   (19151, 500000, 6331, 144000000)]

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

end SquareCover.Layer.Side.Data.S30
