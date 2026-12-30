import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S0

theorem a0 : check frOps (angleData 100027 5000000 27 2500000) = true := by decide +kernel
theorem a1 : check frOps (angleData 50039 2500000 3 312500) = true := by decide +kernel
theorem a2 : check frOps (angleData 200247 10000000 43 5000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 200329 10000000 39 5000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 100213 5000000 29 2500000) = true := by decide +kernel
theorem a5 : check frOps (angleData 25067 1250000 13 1250000) = true := by decide +kernel
theorem a6 : check frOps (angleData 40127 2000000 47 5000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 50181 2500000 21 2500000) = true := by decide +kernel
theorem a8 : check frOps (angleData 50201 2500000 19 2500000) = true := by decide +kernel
theorem a9 : check frOps (angleData 200899 10000000 57 5000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 201007 10000000 51 5000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 12569 625000 23 2500000) = true := by decide +kernel
theorem a12 : check frOps (angleData 201191 10000000 41 5000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 100647 5000000 31 2500000) = true := by decide +kernel
theorem a14 : check frOps (angleData 50353 2500000 7 625000) = true := by decide +kernel
theorem a15 : check frOps (angleData 100759 5000000 1 100000) = true := by decide +kernel
theorem a16 : check frOps (angleData 201613 10000000 9 1000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 201699 10000000 41 5000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 201801 10000000 61 5000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 201917 10000000 11 1000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 202021 10000000 49 5000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 101057 5000000 11 1250000) = true := by decide +kernel
theorem a22 : check frOps (angleData 101099 5000000 1 125000) = true := by decide +kernel
theorem a23 : check frOps (angleData 101149 5000000 3 250000) = true := by decide +kernel
theorem a24 : check frOps (angleData 50603 2500000 27 2500000) = true := by decide +kernel
theorem a25 : check frOps (angleData 101257 5000000 3 312500) = true := by decide +kernel
theorem a26 : check frOps (angleData 40521 2000000 43 5000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 202687 10000000 39 5000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 40557 2000000 59 5000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 202897 10000000 53 5000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 202997 10000000 47 5000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 101543 5000000 21 2500000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(100027, 5000000, 27, 2500000),
   (50039, 2500000, 3, 312500),
   (200247, 10000000, 43, 5000000),
   (200329, 10000000, 39, 5000000),
   (100213, 5000000, 29, 2500000),
   (25067, 1250000, 13, 1250000),
   (40127, 2000000, 47, 5000000),
   (50181, 2500000, 21, 2500000),
   (50201, 2500000, 19, 2500000),
   (200899, 10000000, 57, 5000000),
   (201007, 10000000, 51, 5000000),
   (12569, 625000, 23, 2500000),
   (201191, 10000000, 41, 5000000),
   (100647, 5000000, 31, 2500000),
   (50353, 2500000, 7, 625000),
   (100759, 5000000, 1, 100000),
   (201613, 10000000, 9, 1000000),
   (201699, 10000000, 41, 5000000),
   (201801, 10000000, 61, 5000000),
   (201917, 10000000, 11, 1000000),
   (202021, 10000000, 49, 5000000),
   (101057, 5000000, 11, 1250000),
   (101099, 5000000, 1, 125000),
   (101149, 5000000, 3, 250000),
   (50603, 2500000, 27, 2500000),
   (101257, 5000000, 3, 312500),
   (40521, 2000000, 43, 5000000),
   (202687, 10000000, 39, 5000000),
   (40557, 2000000, 59, 5000000),
   (202897, 10000000, 53, 5000000),
   (202997, 10000000, 47, 5000000),
   (101543, 5000000, 21, 2500000)]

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

end SquareCover.Layer.Side.Data.S0
