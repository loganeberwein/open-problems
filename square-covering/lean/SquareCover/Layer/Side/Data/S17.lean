import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S17

theorem a0 : check frOps (angleData 67867 2500000 1567 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 135827 5000000 1409 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 271821 10000000 1263 80000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 271971 10000000 1137 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 272149 10000000 1711 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 8511 312500 1537 80000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 54507 2000000 1391 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 2727 100000 1249 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 17053 625000 1119 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 273023 10000000 1681 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 273223 10000000 1519 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 273403 10000000 1361 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 68391 2500000 243 16000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 54751 2000000 1841 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 273973 10000000 1647 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 274169 10000000 1489 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 54869 2000000 1327 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 274503 10000000 1201 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 274691 10000000 1807 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 54981 2000000 1617 80000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 275097 10000000 291 16000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 27527 1000000 1313 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 137713 5000000 1183 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 27561 1000000 1761 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 275819 10000000 1583 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 276007 10000000 57 3200000) = true := by decide +kernel
theorem a26 : check frOps (angleData 17261 625000 1279 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 34541 1250000 1153 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 276509 10000000 1743 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 69179 2500000 1569 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 138451 5000000 1407 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 277069 10000000 253 16000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(67867, 2500000, 1567, 80000000),
   (135827, 5000000, 1409, 80000000),
   (271821, 10000000, 1263, 80000000),
   (271971, 10000000, 1137, 80000000),
   (272149, 10000000, 1711, 80000000),
   (8511, 312500, 1537, 80000000),
   (54507, 2000000, 1391, 80000000),
   (2727, 100000, 1249, 80000000),
   (17053, 625000, 1119, 80000000),
   (273023, 10000000, 1681, 80000000),
   (273223, 10000000, 1519, 80000000),
   (273403, 10000000, 1361, 80000000),
   (68391, 2500000, 243, 16000000),
   (54751, 2000000, 1841, 80000000),
   (273973, 10000000, 1647, 80000000),
   (274169, 10000000, 1489, 80000000),
   (54869, 2000000, 1327, 80000000),
   (274503, 10000000, 1201, 80000000),
   (274691, 10000000, 1807, 80000000),
   (54981, 2000000, 1617, 80000000),
   (275097, 10000000, 291, 16000000),
   (27527, 1000000, 1313, 80000000),
   (137713, 5000000, 1183, 80000000),
   (27561, 1000000, 1761, 80000000),
   (275819, 10000000, 1583, 80000000),
   (276007, 10000000, 57, 3200000),
   (17261, 625000, 1279, 80000000),
   (34541, 1250000, 1153, 80000000),
   (276509, 10000000, 1743, 80000000),
   (69179, 2500000, 1569, 80000000),
   (138451, 5000000, 1407, 80000000),
   (277069, 10000000, 253, 16000000)]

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

end SquareCover.Layer.Side.Data.S17
