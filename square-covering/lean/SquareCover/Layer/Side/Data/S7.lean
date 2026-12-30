import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S7

theorem a0 : check frOps (angleData 224397 10000000 6767 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 44903 2000000 409 28800000) = true := by decide +kernel
theorem a2 : check frOps (angleData 4493 200000 1843 144000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 224771 10000000 8209 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 2811 125000 7487 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 22501 1000000 11233 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 112579 5000000 10079 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 225291 10000000 9073 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 22541 1000000 8063 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 225517 10000000 1469 144000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 56411 2500000 10943 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 56447 2500000 9793 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 225917 10000000 8783 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 226033 10000000 7921 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 113069 5000000 7199 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 113131 5000000 10657 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 226403 10000000 9647 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 22653 1000000 8641 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 56661 2500000 311 28800000) = true := by decide +kernel
theorem a19 : check frOps (angleData 226747 10000000 7057 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 226869 10000000 10511 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 3547 156250 1901 144000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 227133 10000000 1699 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 45449 2000000 7633 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 113689 5000000 11519 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 227429 10000000 1909 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 22753 1000000 1727 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 4553 200000 2593 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 227787 10000000 2339 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 22791 1000000 2089 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 11401 500000 1871 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 228151 10000000 569 36000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(224397, 10000000, 6767, 720000000),
   (44903, 2000000, 409, 28800000),
   (4493, 200000, 1843, 144000000),
   (224771, 10000000, 8209, 720000000),
   (2811, 125000, 7487, 720000000),
   (22501, 1000000, 11233, 720000000),
   (112579, 5000000, 10079, 720000000),
   (225291, 10000000, 9073, 720000000),
   (22541, 1000000, 8063, 720000000),
   (225517, 10000000, 1469, 144000000),
   (56411, 2500000, 10943, 720000000),
   (56447, 2500000, 9793, 720000000),
   (225917, 10000000, 8783, 720000000),
   (226033, 10000000, 7921, 720000000),
   (113069, 5000000, 7199, 720000000),
   (113131, 5000000, 10657, 720000000),
   (226403, 10000000, 9647, 720000000),
   (22653, 1000000, 8641, 720000000),
   (56661, 2500000, 311, 28800000),
   (226747, 10000000, 7057, 720000000),
   (226869, 10000000, 10511, 720000000),
   (3547, 156250, 1901, 144000000),
   (227133, 10000000, 1699, 144000000),
   (45449, 2000000, 7633, 720000000),
   (113689, 5000000, 11519, 720000000),
   (227429, 10000000, 1909, 180000000),
   (22753, 1000000, 1727, 180000000),
   (4553, 200000, 2593, 180000000),
   (227787, 10000000, 2339, 180000000),
   (22791, 1000000, 2089, 180000000),
   (11401, 500000, 1871, 180000000),
   (228151, 10000000, 569, 36000000)]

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

end SquareCover.Layer.Side.Data.S7
