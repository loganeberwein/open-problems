import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S40

theorem a0 : check frOps (angleData 258863 5000000 1449 20000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 259207 5000000 1303 20000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 519033 10000000 1173 20000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 51959 1000000 211 4000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 520249 10000000 1581 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 521 10000 1423 20000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 130419 2500000 1281 20000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 130571 2500000 1151 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 522831 10000000 1037 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 523479 10000000 311 4000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 262109 5000000 1401 20000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 524883 10000000 1259 20000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 525481 10000000 1133 20000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 526019 10000000 1019 20000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 8229 156250 1529 20000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 263691 5000000 11 160000) = true := by decide +kernel
theorem a16 : check frOps (angleData 105607 2000000 1237 20000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 528623 10000000 223 4000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 4134 78125 1001 20000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 264889 5000000 1503 20000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 132623 2500000 1353 20000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 106227 2000000 1219 20000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 265857 5000000 1097 20000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 532399 10000000 1643 20000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 533179 10000000 1477 20000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 533881 10000000 1331 20000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 534513 10000000 1197 20000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 535081 10000000 43 800000) = true := by decide +kernel
theorem a28 : check frOps (angleData 267877 5000000 1617 20000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 107121 2000000 7181 144000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 536229 10000000 53951 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 536941 10000000 48577 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(258863, 5000000, 1449, 20000000),
   (259207, 5000000, 1303, 20000000),
   (519033, 10000000, 1173, 20000000),
   (51959, 1000000, 211, 4000000),
   (520249, 10000000, 1581, 20000000),
   (521, 10000, 1423, 20000000),
   (130419, 2500000, 1281, 20000000),
   (130571, 2500000, 1151, 20000000),
   (522831, 10000000, 1037, 20000000),
   (523479, 10000000, 311, 4000000),
   (262109, 5000000, 1401, 20000000),
   (524883, 10000000, 1259, 20000000),
   (525481, 10000000, 1133, 20000000),
   (526019, 10000000, 1019, 20000000),
   (8229, 156250, 1529, 20000000),
   (263691, 5000000, 11, 160000),
   (105607, 2000000, 1237, 20000000),
   (528623, 10000000, 223, 4000000),
   (4134, 78125, 1001, 20000000),
   (264889, 5000000, 1503, 20000000),
   (132623, 2500000, 1353, 20000000),
   (106227, 2000000, 1219, 20000000),
   (265857, 5000000, 1097, 20000000),
   (532399, 10000000, 1643, 20000000),
   (533179, 10000000, 1477, 20000000),
   (533881, 10000000, 1331, 20000000),
   (534513, 10000000, 1197, 20000000),
   (535081, 10000000, 43, 800000),
   (267877, 5000000, 1617, 20000000),
   (107121, 2000000, 7181, 144000000),
   (536229, 10000000, 53951, 720000000),
   (536941, 10000000, 48577, 720000000)]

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

end SquareCover.Layer.Side.Data.S40
