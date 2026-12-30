import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S3

theorem a0 : check frOps (angleData 209711 10000000 9359 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 41967 2000000 8497 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 209947 10000000 7631 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 210047 10000000 6769 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 210137 10000000 6191 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 52561 2500000 9217 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 105183 5000000 8351 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 52619 2500000 7489 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 105287 5000000 6623 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 105331 5000000 6049 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 210767 10000000 9071 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 105443 5000000 1613 144000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 210993 10000000 7343 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 211089 10000000 6481 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 105601 5000000 9791 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 211331 10000000 1757 144000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 211447 10000000 7919 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 211551 10000000 7057 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 42329 2000000 6479 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 211757 10000000 9649 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 52971 2500000 8639 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 105999 5000000 7777 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 212101 10000000 1411 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 106097 5000000 6337 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 13269 625000 9503 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 212429 10000000 8497 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 212541 10000000 7631 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 212641 10000000 6769 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 212731 10000000 6191 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 106419 5000000 9217 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 1331 62500 8351 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 21307 1000000 7489 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(209711, 10000000, 9359, 720000000),
   (41967, 2000000, 8497, 720000000),
   (209947, 10000000, 7631, 720000000),
   (210047, 10000000, 6769, 720000000),
   (210137, 10000000, 6191, 720000000),
   (52561, 2500000, 9217, 720000000),
   (105183, 5000000, 8351, 720000000),
   (52619, 2500000, 7489, 720000000),
   (105287, 5000000, 6623, 720000000),
   (105331, 5000000, 6049, 720000000),
   (210767, 10000000, 9071, 720000000),
   (105443, 5000000, 1613, 144000000),
   (210993, 10000000, 7343, 720000000),
   (211089, 10000000, 6481, 720000000),
   (105601, 5000000, 9791, 720000000),
   (211331, 10000000, 1757, 144000000),
   (211447, 10000000, 7919, 720000000),
   (211551, 10000000, 7057, 720000000),
   (42329, 2000000, 6479, 720000000),
   (211757, 10000000, 9649, 720000000),
   (52971, 2500000, 8639, 720000000),
   (105999, 5000000, 7777, 720000000),
   (212101, 10000000, 1411, 144000000),
   (106097, 5000000, 6337, 720000000),
   (13269, 625000, 9503, 720000000),
   (212429, 10000000, 8497, 720000000),
   (212541, 10000000, 7631, 720000000),
   (212641, 10000000, 6769, 720000000),
   (212731, 10000000, 6191, 720000000),
   (106419, 5000000, 9217, 720000000),
   (1331, 62500, 8351, 720000000),
   (21307, 1000000, 7489, 720000000)]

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

end SquareCover.Layer.Side.Data.S3
