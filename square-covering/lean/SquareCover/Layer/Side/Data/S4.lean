import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S4

theorem a0 : check frOps (angleData 213169 10000000 6767 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 106643 5000000 10081 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 213419 10000000 9071 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 213539 10000000 8209 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 213647 10000000 7343 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 13359 625000 53 5760000) = true := by decide +kernel
theorem a6 : check frOps (angleData 213859 10000000 1987 144000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 21399 1000000 8929 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 214107 10000000 7919 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 53553 2500000 7201 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 214307 10000000 6479 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 214419 10000000 9649 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 107273 5000000 8639 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 10733 500000 7777 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 214763 10000000 1411 144000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 26857 1250000 6337 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 107483 5000000 9503 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 215091 10000000 8497 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 215203 10000000 7631 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 26913 1250000 6913 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 1683 78125 10367 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 5389 250000 9217 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 107841 5000000 8351 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 13487 625000 7489 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 215891 10000000 6767 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 27001 1250000 10081 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 216141 10000000 9071 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 216261 10000000 8209 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 216369 10000000 7343 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 108233 5000000 53 5760000) = true := by decide +kernel
theorem a30 : check frOps (angleData 216581 10000000 1987 144000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 27089 1250000 8929 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(213169, 10000000, 6767, 720000000),
   (106643, 5000000, 10081, 720000000),
   (213419, 10000000, 9071, 720000000),
   (213539, 10000000, 8209, 720000000),
   (213647, 10000000, 7343, 720000000),
   (13359, 625000, 53, 5760000),
   (213859, 10000000, 1987, 144000000),
   (21399, 1000000, 8929, 720000000),
   (214107, 10000000, 7919, 720000000),
   (53553, 2500000, 7201, 720000000),
   (214307, 10000000, 6479, 720000000),
   (214419, 10000000, 9649, 720000000),
   (107273, 5000000, 8639, 720000000),
   (10733, 500000, 7777, 720000000),
   (214763, 10000000, 1411, 144000000),
   (26857, 1250000, 6337, 720000000),
   (107483, 5000000, 9503, 720000000),
   (215091, 10000000, 8497, 720000000),
   (215203, 10000000, 7631, 720000000),
   (26913, 1250000, 6913, 720000000),
   (1683, 78125, 10367, 720000000),
   (5389, 250000, 9217, 720000000),
   (107841, 5000000, 8351, 720000000),
   (13487, 625000, 7489, 720000000),
   (215891, 10000000, 6767, 720000000),
   (27001, 1250000, 10081, 720000000),
   (216141, 10000000, 9071, 720000000),
   (216261, 10000000, 8209, 720000000),
   (216369, 10000000, 7343, 720000000),
   (108233, 5000000, 53, 5760000),
   (216581, 10000000, 1987, 144000000),
   (27089, 1250000, 8929, 720000000)]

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

end SquareCover.Layer.Side.Data.S4
