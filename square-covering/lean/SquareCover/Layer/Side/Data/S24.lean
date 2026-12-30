import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S24

theorem a0 : check frOps (angleData 1989 62500 1063 45000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 63693 2000000 481 22500000) = true := by decide +kernel
theorem a2 : check frOps (angleData 79667 2500000 173 9000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 79727 2500000 259 9000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 319181 10000000 581 22500000) = true := by decide +kernel
theorem a5 : check frOps (angleData 159713 5000000 1043 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 159823 5000000 937 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 319907 10000000 353 11250000) = true := by decide +kernel
theorem a8 : check frOps (angleData 64041 2000000 127 4500000) = true := by decide +kernel
theorem a9 : check frOps (angleData 320473 10000000 571 22500000) = true := by decide +kernel
theorem a10 : check frOps (angleData 160357 5000000 1027 45000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 320931 10000000 463 22500000) = true := by decide +kernel
theorem a12 : check frOps (angleData 80297 2500000 1387 45000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 321481 10000000 1 36000) = true := by decide +kernel
theorem a14 : check frOps (angleData 64349 2000000 563 22500000) = true := by decide +kernel
theorem a15 : check frOps (angleData 160991 5000000 1007 45000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 64439 2000000 91 4500000) = true := by decide +kernel
theorem a17 : check frOps (angleData 20153 625000 1367 45000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 20171 625000 49 1800000) = true := by decide +kernel
theorem a19 : check frOps (angleData 64599 2000000 553 22500000) = true := by decide +kernel
theorem a20 : check frOps (angleData 80807 2500000 991 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 323437 10000000 89 4500000) = true := by decide +kernel
theorem a22 : check frOps (angleData 64737 2000000 671 22500000) = true := by decide +kernel
theorem a23 : check frOps (angleData 2531 78125 241 9000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 162111 5000000 1081 45000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 6489 200000 971 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 64931 2000000 437 22500000) = true := by decide +kernel
theorem a27 : check frOps (angleData 162449 5000000 1313 45000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 13007 400000 59 2250000) = true := by decide +kernel
theorem a29 : check frOps (angleData 20339 625000 1061 45000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 20353 625000 191 9000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 162957 5000000 1439 45000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(1989, 62500, 1063, 45000000),
   (63693, 2000000, 481, 22500000),
   (79667, 2500000, 173, 9000000),
   (79727, 2500000, 259, 9000000),
   (319181, 10000000, 581, 22500000),
   (159713, 5000000, 1043, 45000000),
   (159823, 5000000, 937, 45000000),
   (319907, 10000000, 353, 11250000),
   (64041, 2000000, 127, 4500000),
   (320473, 10000000, 571, 22500000),
   (160357, 5000000, 1027, 45000000),
   (320931, 10000000, 463, 22500000),
   (80297, 2500000, 1387, 45000000),
   (321481, 10000000, 1, 36000),
   (64349, 2000000, 563, 22500000),
   (160991, 5000000, 1007, 45000000),
   (64439, 2000000, 91, 4500000),
   (20153, 625000, 1367, 45000000),
   (20171, 625000, 49, 1800000),
   (64599, 2000000, 553, 22500000),
   (80807, 2500000, 991, 45000000),
   (323437, 10000000, 89, 4500000),
   (64737, 2000000, 671, 22500000),
   (2531, 78125, 241, 9000000),
   (162111, 5000000, 1081, 45000000),
   (6489, 200000, 971, 45000000),
   (64931, 2000000, 437, 22500000),
   (162449, 5000000, 1313, 45000000),
   (13007, 400000, 59, 2250000),
   (20339, 625000, 1061, 45000000),
   (20353, 625000, 191, 9000000),
   (162957, 5000000, 1439, 45000000)]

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

end SquareCover.Layer.Side.Data.S24
