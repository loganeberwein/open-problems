import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S15

theorem a0 : check frOps (angleData 52117 2000000 131 7200000) = true := by decide +kernel
theorem a1 : check frOps (angleData 130379 5000000 2953 180000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 130457 5000000 2663 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 130527 5000000 2377 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 13061 500000 3599 180000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 26141 1000000 3241 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 261581 10000000 583 36000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 52337 2000000 57 3200000) = true := by decide +kernel
theorem a8 : check frOps (angleData 52371 2000000 259 16000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 32751 1250000 1153 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 52429 2000000 1039 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 65577 2500000 1569 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 131247 5000000 1407 80000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 262661 10000000 253 16000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 262811 10000000 227 16000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 262989 10000000 1713 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 32899 1250000 307 16000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 131687 5000000 1377 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 263537 10000000 1231 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 263683 10000000 221 16000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 263857 10000000 1679 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 33007 1250000 301 16000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 52847 2000000 1359 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 66099 2500000 1217 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 13227 500000 1087 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 264711 10000000 1649 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 132453 5000000 1471 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 265081 10000000 1329 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 265239 10000000 1199 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 265381 10000000 1073 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 265549 10000000 323 16000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 13287 500000 1441 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(52117, 2000000, 131, 7200000),
   (130379, 5000000, 2953, 180000000),
   (130457, 5000000, 2663, 180000000),
   (130527, 5000000, 2377, 180000000),
   (13061, 500000, 3599, 180000000),
   (26141, 1000000, 3241, 180000000),
   (261581, 10000000, 583, 36000000),
   (52337, 2000000, 57, 3200000),
   (52371, 2000000, 259, 16000000),
   (32751, 1250000, 1153, 80000000),
   (52429, 2000000, 1039, 80000000),
   (65577, 2500000, 1569, 80000000),
   (131247, 5000000, 1407, 80000000),
   (262661, 10000000, 253, 16000000),
   (262811, 10000000, 227, 16000000),
   (262989, 10000000, 1713, 80000000),
   (32899, 1250000, 307, 16000000),
   (131687, 5000000, 1377, 80000000),
   (263537, 10000000, 1231, 80000000),
   (263683, 10000000, 221, 16000000),
   (263857, 10000000, 1679, 80000000),
   (33007, 1250000, 301, 16000000),
   (52847, 2000000, 1359, 80000000),
   (66099, 2500000, 1217, 80000000),
   (13227, 500000, 1087, 80000000),
   (264711, 10000000, 1649, 80000000),
   (132453, 5000000, 1471, 80000000),
   (265081, 10000000, 1329, 80000000),
   (265239, 10000000, 1199, 80000000),
   (265381, 10000000, 1073, 80000000),
   (265549, 10000000, 323, 16000000),
   (13287, 500000, 1441, 80000000)]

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

end SquareCover.Layer.Side.Data.S15
