import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S16

theorem a0 : check frOps (angleData 265911 10000000 259 16000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 53213 2000000 1169 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 66551 2500000 211 16000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 266369 10000000 317 16000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 266557 10000000 1423 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 133363 5000000 1281 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 133439 5000000 1151 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 133529 5000000 1729 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 267263 10000000 1551 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 267447 10000000 1393 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 66903 2500000 1247 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 3347 125000 1121 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 8373 312500 339 16000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 268137 10000000 1521 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 134159 5000000 11 640000) = true := by decide +kernel
theorem a15 : check frOps (angleData 268481 10000000 1233 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 268627 10000000 1103 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 84 3125 333 16000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 268997 10000000 1487 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 134587 5000000 269 16000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 269333 10000000 1199 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 67369 2500000 1089 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 134823 5000000 1631 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 269839 10000000 1457 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 67503 2500000 1311 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 33771 1250000 237 16000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 270353 10000000 71 3200000) = true := by decide +kernel
theorem a27 : check frOps (angleData 67641 2500000 1601 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 135377 5000000 1439 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 10837 400000 1297 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 271079 10000000 1167 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 271261 10000000 349 16000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(265911, 10000000, 259, 16000000),
   (53213, 2000000, 1169, 80000000),
   (66551, 2500000, 211, 16000000),
   (266369, 10000000, 317, 16000000),
   (266557, 10000000, 1423, 80000000),
   (133363, 5000000, 1281, 80000000),
   (133439, 5000000, 1151, 80000000),
   (133529, 5000000, 1729, 80000000),
   (267263, 10000000, 1551, 80000000),
   (267447, 10000000, 1393, 80000000),
   (66903, 2500000, 1247, 80000000),
   (3347, 125000, 1121, 80000000),
   (8373, 312500, 339, 16000000),
   (268137, 10000000, 1521, 80000000),
   (134159, 5000000, 11, 640000),
   (268481, 10000000, 1233, 80000000),
   (268627, 10000000, 1103, 80000000),
   (84, 3125, 333, 16000000),
   (268997, 10000000, 1487, 80000000),
   (134587, 5000000, 269, 16000000),
   (269333, 10000000, 1199, 80000000),
   (67369, 2500000, 1089, 80000000),
   (134823, 5000000, 1631, 80000000),
   (269839, 10000000, 1457, 80000000),
   (67503, 2500000, 1311, 80000000),
   (33771, 1250000, 237, 16000000),
   (270353, 10000000, 71, 3200000),
   (67641, 2500000, 1601, 80000000),
   (135377, 5000000, 1439, 80000000),
   (10837, 400000, 1297, 80000000),
   (271079, 10000000, 1167, 80000000),
   (271261, 10000000, 349, 16000000)]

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

end SquareCover.Layer.Side.Data.S16
