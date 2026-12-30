import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S19

theorem a0 : check frOps (angleData 283357 10000000 1359 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 283519 10000000 1233 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 283711 10000000 1839 80000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 28393 1000000 333 16000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 284127 10000000 1487 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 17769 625000 269 16000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 284463 10000000 1199 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 284651 10000000 1809 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 142433 5000000 1631 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 285059 10000000 1457 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 17827 625000 1311 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 142719 5000000 397 16000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 285673 10000000 71 3200000) = true := by decide +kernel
theorem a13 : check frOps (angleData 71471 2500000 1601 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 143037 5000000 1439 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 57249 2000000 1297 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 286447 10000000 387 16000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 286677 10000000 349 16000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 71721 2500000 1567 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 28707 1000000 1409 80000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 287237 10000000 1263 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 57487 2000000 381 16000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 287661 10000000 1711 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 35983 1250000 1537 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 288047 10000000 1391 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 72053 2500000 1249 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 288407 10000000 1871 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 288629 10000000 1681 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 288829 10000000 1519 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 289009 10000000 1361 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 144611 5000000 2047 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 57893 2000000 1841 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(283357, 10000000, 1359, 80000000),
   (283519, 10000000, 1233, 80000000),
   (283711, 10000000, 1839, 80000000),
   (28393, 1000000, 333, 16000000),
   (284127, 10000000, 1487, 80000000),
   (17769, 625000, 269, 16000000),
   (284463, 10000000, 1199, 80000000),
   (284651, 10000000, 1809, 80000000),
   (142433, 5000000, 1631, 80000000),
   (285059, 10000000, 1457, 80000000),
   (17827, 625000, 1311, 80000000),
   (142719, 5000000, 397, 16000000),
   (285673, 10000000, 71, 3200000),
   (71471, 2500000, 1601, 80000000),
   (143037, 5000000, 1439, 80000000),
   (57249, 2000000, 1297, 80000000),
   (286447, 10000000, 387, 16000000),
   (286677, 10000000, 349, 16000000),
   (71721, 2500000, 1567, 80000000),
   (28707, 1000000, 1409, 80000000),
   (287237, 10000000, 1263, 80000000),
   (57487, 2000000, 381, 16000000),
   (287661, 10000000, 1711, 80000000),
   (35983, 1250000, 1537, 80000000),
   (288047, 10000000, 1391, 80000000),
   (72053, 2500000, 1249, 80000000),
   (288407, 10000000, 1871, 80000000),
   (288629, 10000000, 1681, 80000000),
   (288829, 10000000, 1519, 80000000),
   (289009, 10000000, 1361, 80000000),
   (144611, 5000000, 2047, 80000000),
   (57893, 2000000, 1841, 80000000)]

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

end SquareCover.Layer.Side.Data.S19
