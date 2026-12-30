import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S57

theorem a0 : check frOps (angleData 192787 1250000 13487 180000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 1543233 10000000 4049 36000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 1544639 10000000 30371 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 386687 2500000 45553 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 1549911 10000000 13663 36000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 310931 2000000 102469 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 390443 2500000 153743 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 49139 312500 230593 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 794231 5000000 345911 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 403121 2500000 518881 180000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 824259 5000000 778343 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 1689597 10000000 700501 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 215821 1250000 126091 36000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 435037 2500000 3993 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 435193 2500000 5991 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 435427 2500000 1797 16000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 1743113 10000000 2699 16000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 1745221 10000000 20233 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 1748383 10000000 30359 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 1753127 10000000 9109 16000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 440061 2500000 68327 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 44273 250000 102489 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 893467 5000000 30747 16000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 452739 2500000 230617 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 919171 5000000 207559 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 1870773 10000000 311337 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 59617 312500 280199 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 1941017 10000000 252169 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 244039 1250000 281 5625000) = true := by decide +kernel
theorem a29 : check frOps (angleData 244117 1250000 421 5625000) = true := by decide +kernel
theorem a30 : check frOps (angleData 122117 625000 79 703125) = true := by decide +kernel
theorem a31 : check frOps (angleData 1955277 10000000 7589 45000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(192787, 1250000, 13487, 180000000),
   (1543233, 10000000, 4049, 36000000),
   (1544639, 10000000, 30371, 180000000),
   (386687, 2500000, 45553, 180000000),
   (1549911, 10000000, 13663, 36000000),
   (310931, 2000000, 102469, 180000000),
   (390443, 2500000, 153743, 180000000),
   (49139, 312500, 230593, 180000000),
   (794231, 5000000, 345911, 180000000),
   (403121, 2500000, 518881, 180000000),
   (824259, 5000000, 778343, 180000000),
   (1689597, 10000000, 700501, 180000000),
   (215821, 1250000, 126091, 36000000),
   (435037, 2500000, 3993, 80000000),
   (435193, 2500000, 5991, 80000000),
   (435427, 2500000, 1797, 16000000),
   (1743113, 10000000, 2699, 16000000),
   (1745221, 10000000, 20233, 80000000),
   (1748383, 10000000, 30359, 80000000),
   (1753127, 10000000, 9109, 16000000),
   (440061, 2500000, 68327, 80000000),
   (44273, 250000, 102489, 80000000),
   (893467, 5000000, 30747, 16000000),
   (452739, 2500000, 230617, 80000000),
   (919171, 5000000, 207559, 80000000),
   (1870773, 10000000, 311337, 80000000),
   (59617, 312500, 280199, 80000000),
   (1941017, 10000000, 252169, 80000000),
   (244039, 1250000, 281, 5625000),
   (244117, 1250000, 421, 5625000),
   (122117, 625000, 79, 703125),
   (1955277, 10000000, 7589, 45000000)]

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

end SquareCover.Layer.Side.Data.S57
