import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S62

theorem a0 : check frOps (angleData 208831 625000 186801 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 1681739 5000000 168111 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 3383441 10000000 151297 80000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 53147 156250 5447 3200000) = true := by decide +kernel
theorem a4 : check frOps (angleData 1708789 5000000 24509 16000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 1718363 5000000 183823 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 691711 2000000 165441 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 3478201 10000000 29779 16000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 1747941 5000000 134001 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 702359 2000000 120607 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 1756371 5000000 8977 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 1756683 5000000 13487 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 3514303 10000000 4049 36000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 3515709 10000000 30371 180000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 1758909 5000000 45553 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 3520981 10000000 13663 36000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 141029 400000 102469 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 1766421 5000000 153743 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 1771759 5000000 230593 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 889883 2500000 345911 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 3577789 10000000 311341 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 179711 500000 11207 7200000) = true := by decide +kernel
theorem a22 : check frOps (angleData 3613677 10000000 420277 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 1817929 5000000 378239 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 3655821 10000000 340429 180000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 918447 2500000 306383 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 1844979 5000000 275737 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 3709107 10000000 413627 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 3730937 10000000 372253 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 468823 1250000 335039 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 1884133 5000000 301513 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 3784179 10000000 54271 36000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(208831, 625000, 186801, 80000000),
   (1681739, 5000000, 168111, 80000000),
   (3383441, 10000000, 151297, 80000000),
   (53147, 156250, 5447, 3200000),
   (1708789, 5000000, 24509, 16000000),
   (1718363, 5000000, 183823, 80000000),
   (691711, 2000000, 165441, 80000000),
   (3478201, 10000000, 29779, 16000000),
   (1747941, 5000000, 134001, 80000000),
   (702359, 2000000, 120607, 80000000),
   (1756371, 5000000, 8977, 180000000),
   (1756683, 5000000, 13487, 180000000),
   (3514303, 10000000, 4049, 36000000),
   (3515709, 10000000, 30371, 180000000),
   (1758909, 5000000, 45553, 180000000),
   (3520981, 10000000, 13663, 36000000),
   (141029, 400000, 102469, 180000000),
   (1766421, 5000000, 153743, 180000000),
   (1771759, 5000000, 230593, 180000000),
   (889883, 2500000, 345911, 180000000),
   (3577789, 10000000, 311341, 180000000),
   (179711, 500000, 11207, 7200000),
   (3613677, 10000000, 420277, 180000000),
   (1817929, 5000000, 378239, 180000000),
   (3655821, 10000000, 340429, 180000000),
   (918447, 2500000, 306383, 180000000),
   (1844979, 5000000, 275737, 180000000),
   (3709107, 10000000, 413627, 180000000),
   (3730937, 10000000, 372253, 180000000),
   (468823, 1250000, 335039, 180000000),
   (1884133, 5000000, 301513, 180000000),
   (3784179, 10000000, 54271, 36000000)]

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

end SquareCover.Layer.Side.Data.S62
