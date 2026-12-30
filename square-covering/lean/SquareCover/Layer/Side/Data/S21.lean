import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S21

theorem a0 : check frOps (angleData 296311 10000000 1999 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 74137 2500000 1793 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 296761 10000000 323 16000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 296953 10000000 1457 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 14859 500000 87 3200000) = true := by decide +kernel
theorem a5 : check frOps (angleData 297439 10000000 1969 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 37209 1250000 1759 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 297881 10000000 317 16000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 298069 10000000 1423 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 74573 2500000 429 16000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 149273 5000000 1919 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 149387 5000000 1729 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 298979 10000000 1551 80000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 299163 10000000 1393 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 149691 5000000 2111 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 18727 625000 1889 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 18741 625000 339 16000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 150029 5000000 1537 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 3753 125000 11 640000) = true := by decide +kernel
theorem a19 : check frOps (angleData 60091 2000000 413 16000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 3007 100000 371 16000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 7523 250000 333 16000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 150559 5000000 1503 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 18831 625000 269 16000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 301507 10000000 2031 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 75437 2500000 73 3200000) = true := by decide +kernel
theorem a26 : check frOps (angleData 75491 2500000 1631 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 151079 5000000 1473 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 75597 2500000 2207 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 6053 200000 397 16000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 151443 5000000 1791 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 151549 5000000 1601 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(296311, 10000000, 1999, 80000000),
   (74137, 2500000, 1793, 80000000),
   (296761, 10000000, 323, 16000000),
   (296953, 10000000, 1457, 80000000),
   (14859, 500000, 87, 3200000),
   (297439, 10000000, 1969, 80000000),
   (37209, 1250000, 1759, 80000000),
   (297881, 10000000, 317, 16000000),
   (298069, 10000000, 1423, 80000000),
   (74573, 2500000, 429, 16000000),
   (149273, 5000000, 1919, 80000000),
   (149387, 5000000, 1729, 80000000),
   (298979, 10000000, 1551, 80000000),
   (299163, 10000000, 1393, 80000000),
   (149691, 5000000, 2111, 80000000),
   (18727, 625000, 1889, 80000000),
   (18741, 625000, 339, 16000000),
   (150029, 5000000, 1537, 80000000),
   (3753, 125000, 11, 640000),
   (60091, 2000000, 413, 16000000),
   (3007, 100000, 371, 16000000),
   (7523, 250000, 333, 16000000),
   (150559, 5000000, 1503, 80000000),
   (18831, 625000, 269, 16000000),
   (301507, 10000000, 2031, 80000000),
   (75437, 2500000, 73, 3200000),
   (75491, 2500000, 1631, 80000000),
   (151079, 5000000, 1473, 80000000),
   (75597, 2500000, 2207, 80000000),
   (6053, 200000, 397, 16000000),
   (151443, 5000000, 1791, 80000000),
   (151549, 5000000, 1601, 80000000)]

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

end SquareCover.Layer.Side.Data.S21
