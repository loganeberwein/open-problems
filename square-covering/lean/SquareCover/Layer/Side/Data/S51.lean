import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S51

theorem a0 : check frOps (angleData 216789 2500000 12823 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 434339 5000000 11529 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 870047 10000000 83 640000) = true := by decide +kernel
theorem a3 : check frOps (angleData 871669 10000000 15577 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 436759 5000000 14007 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 437591 5000000 12617 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 21917 250000 11351 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 219507 2500000 10217 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 109953 1250000 15319 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 881443 10000000 2757 16000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 22077 250000 12407 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 884553 10000000 11161 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 884649 10000000 8989 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 885273 10000000 539 7200000) = true := by decide +kernel
theorem a14 : check frOps (angleData 886209 10000000 20221 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 443807 5000000 30359 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 6947 78125 27313 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 890657 10000000 24563 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 223091 2500000 36889 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 89431 1000000 33167 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 896061 10000000 29869 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 897637 10000000 26867 180000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 179811 2000000 24181 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 180147 2000000 36299 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 18053 200000 32641 180000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 904373 10000000 29387 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 226481 2500000 26449 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 22683 250000 23807 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 908973 10000000 35701 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 910857 10000000 32123 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 114069 1250000 28897 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 914077 10000000 26003 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(216789, 2500000, 12823, 80000000),
   (434339, 5000000, 11529, 80000000),
   (870047, 10000000, 83, 640000),
   (871669, 10000000, 15577, 80000000),
   (436759, 5000000, 14007, 80000000),
   (437591, 5000000, 12617, 80000000),
   (21917, 250000, 11351, 80000000),
   (219507, 2500000, 10217, 80000000),
   (109953, 1250000, 15319, 80000000),
   (881443, 10000000, 2757, 16000000),
   (22077, 250000, 12407, 80000000),
   (884553, 10000000, 11161, 80000000),
   (884649, 10000000, 8989, 180000000),
   (885273, 10000000, 539, 7200000),
   (886209, 10000000, 20221, 180000000),
   (443807, 5000000, 30359, 180000000),
   (6947, 78125, 27313, 180000000),
   (890657, 10000000, 24563, 180000000),
   (223091, 2500000, 36889, 180000000),
   (89431, 1000000, 33167, 180000000),
   (896061, 10000000, 29869, 180000000),
   (897637, 10000000, 26867, 180000000),
   (179811, 2000000, 24181, 180000000),
   (180147, 2000000, 36299, 180000000),
   (18053, 200000, 32641, 180000000),
   (904373, 10000000, 29387, 180000000),
   (226481, 2500000, 26449, 180000000),
   (22683, 250000, 23807, 180000000),
   (908973, 10000000, 35701, 180000000),
   (910857, 10000000, 32123, 180000000),
   (114069, 1250000, 28897, 180000000),
   (914077, 10000000, 26003, 180000000)]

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

end SquareCover.Layer.Side.Data.S51
