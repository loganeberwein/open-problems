import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S6

theorem a0 : check frOps (angleData 110299 5000000 9503 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 220723 10000000 8497 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 55209 2500000 311 28800000) = true := by decide +kernel
theorem a3 : check frOps (angleData 110469 5000000 6913 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 110529 5000000 10367 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 44239 2000000 9361 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 110659 5000000 8351 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 55357 2500000 7489 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 221527 10000000 6767 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 44329 2000000 409 28800000) = true := by decide +kernel
theorem a10 : check frOps (angleData 11089 500000 1843 144000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 221901 10000000 8209 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 222009 10000000 7343 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 111053 5000000 53 5760000) = true := by decide +kernel
theorem a14 : check frOps (angleData 222221 10000000 1987 144000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 13897 625000 8929 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 22247 1000000 8063 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 13911 625000 7201 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 111351 5000000 10943 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 111423 5000000 9793 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 8919 400000 8783 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 223091 10000000 7921 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 44639 2000000 1411 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 111659 5000000 10657 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 223459 10000000 9647 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 111793 5000000 8641 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 2237 100000 311 28800000) = true := by decide +kernel
theorem a27 : check frOps (angleData 111901 5000000 6913 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 223923 10000000 10511 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 224061 10000000 9361 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 44837 2000000 1699 144000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 224297 10000000 7633 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(110299, 5000000, 9503, 720000000),
   (220723, 10000000, 8497, 720000000),
   (55209, 2500000, 311, 28800000),
   (110469, 5000000, 6913, 720000000),
   (110529, 5000000, 10367, 720000000),
   (44239, 2000000, 9361, 720000000),
   (110659, 5000000, 8351, 720000000),
   (55357, 2500000, 7489, 720000000),
   (221527, 10000000, 6767, 720000000),
   (44329, 2000000, 409, 28800000),
   (11089, 500000, 1843, 144000000),
   (221901, 10000000, 8209, 720000000),
   (222009, 10000000, 7343, 720000000),
   (111053, 5000000, 53, 5760000),
   (222221, 10000000, 1987, 144000000),
   (13897, 625000, 8929, 720000000),
   (22247, 1000000, 8063, 720000000),
   (13911, 625000, 7201, 720000000),
   (111351, 5000000, 10943, 720000000),
   (111423, 5000000, 9793, 720000000),
   (8919, 400000, 8783, 720000000),
   (223091, 10000000, 7921, 720000000),
   (44639, 2000000, 1411, 144000000),
   (111659, 5000000, 10657, 720000000),
   (223459, 10000000, 9647, 720000000),
   (111793, 5000000, 8641, 720000000),
   (2237, 100000, 311, 28800000),
   (111901, 5000000, 6913, 720000000),
   (223923, 10000000, 10511, 720000000),
   (224061, 10000000, 9361, 720000000),
   (44837, 2000000, 1699, 144000000),
   (224297, 10000000, 7633, 720000000)]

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

end SquareCover.Layer.Side.Data.S6
