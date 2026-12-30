import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S1

theorem a0 : check frOps (angleData 25399 1250000 1 78125) = true := by decide +kernel
theorem a1 : check frOps (angleData 203313 10000000 57 5000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 101711 5000000 13 1250000) = true := by decide +kernel
theorem a3 : check frOps (angleData 318 15625 23 2500000) = true := by decide +kernel
theorem a4 : check frOps (angleData 25451 1250000 21 2500000) = true := by decide +kernel
theorem a5 : check frOps (angleData 203713 10000000 63 5000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 25479 1250000 7 625000) = true := by decide +kernel
theorem a7 : check frOps (angleData 203939 10000000 51 5000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 40807 2000000 9 1000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 204121 10000000 41 5000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 204223 10000000 61 5000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 204339 10000000 11 1000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 51111 2500000 1 100000) = true := by decide +kernel
theorem a13 : check frOps (angleData 204539 10000000 9 1000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 12789 625000 1 125000) = true := by decide +kernel
theorem a15 : check frOps (angleData 51181 2500000 3 250000) = true := by decide +kernel
theorem a16 : check frOps (angleData 102419 5000000 27 2500000) = true := by decide +kernel
theorem a17 : check frOps (angleData 204941 10000000 49 5000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 102517 5000000 11 1250000) = true := by decide +kernel
theorem a19 : check frOps (angleData 205117 10000000 39 5000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 41043 2000000 59 5000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 205327 10000000 53 5000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 51357 2500000 3 312500) = true := by decide +kernel
theorem a23 : check frOps (angleData 205519 10000000 43 5000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 102813 5000000 1 78125) = true := by decide +kernel
theorem a25 : check frOps (angleData 51437 2500000 29 2500000) = true := by decide +kernel
theorem a26 : check frOps (angleData 102929 5000000 13 1250000) = true := by decide +kernel
theorem a27 : check frOps (angleData 205957 10000000 47 5000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 103023 5000000 21 2500000) = true := by decide +kernel
theorem a29 : check frOps (angleData 206151 10000000 63 5000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 206271 10000000 57 5000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 206379 10000000 51 5000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(25399, 1250000, 1, 78125),
   (203313, 10000000, 57, 5000000),
   (101711, 5000000, 13, 1250000),
   (318, 15625, 23, 2500000),
   (25451, 1250000, 21, 2500000),
   (203713, 10000000, 63, 5000000),
   (25479, 1250000, 7, 625000),
   (203939, 10000000, 51, 5000000),
   (40807, 2000000, 9, 1000000),
   (204121, 10000000, 41, 5000000),
   (204223, 10000000, 61, 5000000),
   (204339, 10000000, 11, 1000000),
   (51111, 2500000, 1, 100000),
   (204539, 10000000, 9, 1000000),
   (12789, 625000, 1, 125000),
   (51181, 2500000, 3, 250000),
   (102419, 5000000, 27, 2500000),
   (204941, 10000000, 49, 5000000),
   (102517, 5000000, 11, 1250000),
   (205117, 10000000, 39, 5000000),
   (41043, 2000000, 59, 5000000),
   (205327, 10000000, 53, 5000000),
   (51357, 2500000, 3, 312500),
   (205519, 10000000, 43, 5000000),
   (102813, 5000000, 1, 78125),
   (51437, 2500000, 29, 2500000),
   (102929, 5000000, 13, 1250000),
   (205957, 10000000, 47, 5000000),
   (103023, 5000000, 21, 2500000),
   (206151, 10000000, 63, 5000000),
   (206271, 10000000, 57, 5000000),
   (206379, 10000000, 51, 5000000)]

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

end SquareCover.Layer.Side.Data.S1
