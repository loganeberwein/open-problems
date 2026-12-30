import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S20

theorem a0 : check frOps (angleData 289683 10000000 1647 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 289879 10000000 1489 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 58011 2000000 1327 80000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 290263 10000000 2001 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 290501 10000000 1807 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 58143 2000000 1617 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 290907 10000000 291 16000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 7277 250000 1313 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 58257 2000000 1967 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 291519 10000000 1777 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 29173 1000000 1599 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 291919 10000000 57 3200000) = true := by decide +kernel
theorem a12 : check frOps (angleData 292089 10000000 259 16000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 292291 10000000 1937 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 292521 10000000 1743 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 36591 1250000 1569 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 146457 5000000 1407 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 146567 5000000 2113 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 58677 2000000 1903 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 293611 10000000 1713 80000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 146907 5000000 307 16000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 73499 2500000 1377 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 73553 2500000 2079 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 294459 10000000 1873 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 294681 10000000 1679 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 1843 62500 301 16000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 295059 10000000 1359 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 295271 10000000 2033 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 295513 10000000 1839 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 295731 10000000 1649 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 295927 10000000 1487 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 296103 10000000 1329 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(289683, 10000000, 1647, 80000000),
   (289879, 10000000, 1489, 80000000),
   (58011, 2000000, 1327, 80000000),
   (290263, 10000000, 2001, 80000000),
   (290501, 10000000, 1807, 80000000),
   (58143, 2000000, 1617, 80000000),
   (290907, 10000000, 291, 16000000),
   (7277, 250000, 1313, 80000000),
   (58257, 2000000, 1967, 80000000),
   (291519, 10000000, 1777, 80000000),
   (29173, 1000000, 1599, 80000000),
   (291919, 10000000, 57, 3200000),
   (292089, 10000000, 259, 16000000),
   (292291, 10000000, 1937, 80000000),
   (292521, 10000000, 1743, 80000000),
   (36591, 1250000, 1569, 80000000),
   (146457, 5000000, 1407, 80000000),
   (146567, 5000000, 2113, 80000000),
   (58677, 2000000, 1903, 80000000),
   (293611, 10000000, 1713, 80000000),
   (146907, 5000000, 307, 16000000),
   (73499, 2500000, 1377, 80000000),
   (73553, 2500000, 2079, 80000000),
   (294459, 10000000, 1873, 80000000),
   (294681, 10000000, 1679, 80000000),
   (1843, 62500, 301, 16000000),
   (295059, 10000000, 1359, 80000000),
   (295271, 10000000, 2033, 80000000),
   (295513, 10000000, 1839, 80000000),
   (295731, 10000000, 1649, 80000000),
   (295927, 10000000, 1487, 80000000),
   (296103, 10000000, 1329, 80000000)]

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

end SquareCover.Layer.Side.Data.S20
