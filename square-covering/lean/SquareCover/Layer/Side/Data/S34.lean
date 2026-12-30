import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S34

theorem a0 : check frOps (angleData 420293 10000000 30697 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 210349 5000000 27623 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 210531 5000000 24793 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 421493 10000000 37271 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 13187 312500 33433 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 16897 400000 30071 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 211411 5000000 27097 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 423179 10000000 24311 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 211801 5000000 36601 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 84817 2000000 32951 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 424519 10000000 5909 144000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 424909 10000000 5323 144000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 21263 500000 23929 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 106419 2500000 1439 28800000) = true := by decide +kernel
theorem a14 : check frOps (angleData 8523 200000 32281 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 26661 625000 29063 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 426959 10000000 26089 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 427413 10000000 39287 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 427931 10000000 7061 144000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 428397 10000000 31799 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 26801 625000 28537 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 429193 10000000 25751 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 10741 250000 38617 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 430149 10000000 34679 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 430607 10000000 31273 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 431019 10000000 5611 144000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 431389 10000000 1009 28800000) = true := by decide +kernel
theorem a27 : check frOps (angleData 431827 10000000 37847 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 432327 10000000 34153 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 432777 10000000 30647 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 433181 10000000 27529 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 54193 1250000 24743 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(420293, 10000000, 30697, 720000000),
   (210349, 5000000, 27623, 720000000),
   (210531, 5000000, 24793, 720000000),
   (421493, 10000000, 37271, 720000000),
   (13187, 312500, 33433, 720000000),
   (16897, 400000, 30071, 720000000),
   (211411, 5000000, 27097, 720000000),
   (423179, 10000000, 24311, 720000000),
   (211801, 5000000, 36601, 720000000),
   (84817, 2000000, 32951, 720000000),
   (424519, 10000000, 5909, 144000000),
   (424909, 10000000, 5323, 144000000),
   (21263, 500000, 23929, 720000000),
   (106419, 2500000, 1439, 28800000),
   (8523, 200000, 32281, 720000000),
   (26661, 625000, 29063, 720000000),
   (426959, 10000000, 26089, 720000000),
   (427413, 10000000, 39287, 720000000),
   (427931, 10000000, 7061, 144000000),
   (428397, 10000000, 31799, 720000000),
   (26801, 625000, 28537, 720000000),
   (429193, 10000000, 25751, 720000000),
   (10741, 250000, 38617, 720000000),
   (430149, 10000000, 34679, 720000000),
   (430607, 10000000, 31273, 720000000),
   (431019, 10000000, 5611, 144000000),
   (431389, 10000000, 1009, 28800000),
   (431827, 10000000, 37847, 720000000),
   (432327, 10000000, 34153, 720000000),
   (432777, 10000000, 30647, 720000000),
   (433181, 10000000, 27529, 720000000),
   (54193, 1250000, 24743, 720000000)]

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

end SquareCover.Layer.Side.Data.S34
