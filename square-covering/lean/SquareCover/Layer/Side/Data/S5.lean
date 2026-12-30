import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S5

theorem a0 : check frOps (angleData 21683 1000000 8063 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 27117 1250000 7201 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 217031 10000000 6479 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 217143 10000000 9649 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 217271 10000000 8783 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 108693 5000000 7777 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 217489 10000000 1411 144000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 217611 10000000 10513 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 871 40000 9503 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 1743 80000 8497 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 217987 10000000 7631 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 27261 1250000 6913 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 6819 312500 10367 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 43669 2000000 9361 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 54617 2500000 8351 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 109289 5000000 7489 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 218677 10000000 6767 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 109397 5000000 10081 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 218927 10000000 9071 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 219047 10000000 8209 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 43831 2000000 7343 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 54813 2500000 53 5760000) = true := by decide +kernel
theorem a22 : check frOps (angleData 219367 10000000 1987 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 109749 5000000 8929 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 6863 312500 8063 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 109861 5000000 7201 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 219847 10000000 10799 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 219989 10000000 9649 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 220117 10000000 8783 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 27529 1250000 7777 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 44067 2000000 1411 144000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 110229 5000000 10657 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(21683, 1000000, 8063, 720000000),
   (27117, 1250000, 7201, 720000000),
   (217031, 10000000, 6479, 720000000),
   (217143, 10000000, 9649, 720000000),
   (217271, 10000000, 8783, 720000000),
   (108693, 5000000, 7777, 720000000),
   (217489, 10000000, 1411, 144000000),
   (217611, 10000000, 10513, 720000000),
   (871, 40000, 9503, 720000000),
   (1743, 80000, 8497, 720000000),
   (217987, 10000000, 7631, 720000000),
   (27261, 1250000, 6913, 720000000),
   (6819, 312500, 10367, 720000000),
   (43669, 2000000, 9361, 720000000),
   (54617, 2500000, 8351, 720000000),
   (109289, 5000000, 7489, 720000000),
   (218677, 10000000, 6767, 720000000),
   (109397, 5000000, 10081, 720000000),
   (218927, 10000000, 9071, 720000000),
   (219047, 10000000, 8209, 720000000),
   (43831, 2000000, 7343, 720000000),
   (54813, 2500000, 53, 5760000),
   (219367, 10000000, 1987, 144000000),
   (109749, 5000000, 8929, 720000000),
   (6863, 312500, 8063, 720000000),
   (109861, 5000000, 7201, 720000000),
   (219847, 10000000, 10799, 720000000),
   (219989, 10000000, 9649, 720000000),
   (220117, 10000000, 8783, 720000000),
   (27529, 1250000, 7777, 720000000),
   (44067, 2000000, 1411, 144000000),
   (110229, 5000000, 10657, 720000000)]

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

end SquareCover.Layer.Side.Data.S5
