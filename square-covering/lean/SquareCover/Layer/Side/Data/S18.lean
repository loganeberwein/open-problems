import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S18

theorem a0 : check frOps (angleData 138633 5000000 1887 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 27749 1000000 1697 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 69423 2500000 307 16000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 138937 5000000 1377 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 278037 10000000 1231 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 27823 1000000 1857 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 5569 200000 1663 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 34831 1250000 301 16000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 139413 5000000 1343 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 139493 5000000 1217 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 34897 1250000 1823 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 8731 312500 1633 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 139793 5000000 1471 80000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 279761 10000000 1329 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 139959 5000000 1183 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 35013 1250000 1793 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 70079 2500000 1599 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 140253 5000000 1441 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 280677 10000000 259 16000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 280831 10000000 1169 80000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 140507 5000000 1759 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 140611 5000000 1569 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 281409 10000000 1423 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 140789 5000000 1281 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 140889 5000000 1919 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 56401 2000000 1713 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 282209 10000000 1551 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 282393 10000000 1393 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 141279 5000000 1247 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 282753 10000000 1873 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 8843 312500 339 16000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 283177 10000000 1521 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(138633, 5000000, 1887, 80000000),
   (27749, 1000000, 1697, 80000000),
   (69423, 2500000, 307, 16000000),
   (138937, 5000000, 1377, 80000000),
   (278037, 10000000, 1231, 80000000),
   (27823, 1000000, 1857, 80000000),
   (5569, 200000, 1663, 80000000),
   (34831, 1250000, 301, 16000000),
   (139413, 5000000, 1343, 80000000),
   (139493, 5000000, 1217, 80000000),
   (34897, 1250000, 1823, 80000000),
   (8731, 312500, 1633, 80000000),
   (139793, 5000000, 1471, 80000000),
   (279761, 10000000, 1329, 80000000),
   (139959, 5000000, 1183, 80000000),
   (35013, 1250000, 1793, 80000000),
   (70079, 2500000, 1599, 80000000),
   (140253, 5000000, 1441, 80000000),
   (280677, 10000000, 259, 16000000),
   (280831, 10000000, 1169, 80000000),
   (140507, 5000000, 1759, 80000000),
   (140611, 5000000, 1569, 80000000),
   (281409, 10000000, 1423, 80000000),
   (140789, 5000000, 1281, 80000000),
   (140889, 5000000, 1919, 80000000),
   (56401, 2000000, 1713, 80000000),
   (282209, 10000000, 1551, 80000000),
   (282393, 10000000, 1393, 80000000),
   (141279, 5000000, 1247, 80000000),
   (282753, 10000000, 1873, 80000000),
   (8843, 312500, 339, 16000000),
   (283177, 10000000, 1521, 80000000)]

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

end SquareCover.Layer.Side.Data.S18
