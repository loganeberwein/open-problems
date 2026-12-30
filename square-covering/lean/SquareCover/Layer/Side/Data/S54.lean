import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S54

theorem a0 : check frOps (angleData 515669 5000000 24283 144000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 516723 5000000 182137 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 1035849 10000000 32779 144000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 259503 2500000 147577 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 1039959 10000000 132791 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 1041711 10000000 119497 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 208757 2000000 179159 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 1046149 10000000 161257 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 1048277 10000000 5807 28800000) = true := by decide +kernel
theorem a9 : check frOps (angleData 65637 625000 26117 144000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 210383 2000000 117527 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 263489 2500000 176377 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 1056283 10000000 158711 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 1058377 10000000 5713 28800000) = true := by decide +kernel
theorem a14 : check frOps (angleData 1060261 10000000 128471 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 265623 2500000 192793 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 266259 2500000 173543 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 42693 400000 156073 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 213877 2000000 140567 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 1071239 10000000 126409 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 536717 5000000 189671 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1075937 10000000 170761 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 107819 1000000 153671 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 1080217 10000000 138217 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 1082041 10000000 124439 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 1084201 10000000 186601 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 1086663 10000000 167927 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 1088879 10000000 151177 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 1090873 10000000 135959 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 546617 5000000 8161 28800000) = true := by decide +kernel
theorem a30 : check frOps (angleData 547963 5000000 183623 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 1098349 10000000 165289 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(515669, 5000000, 24283, 144000000),
   (516723, 5000000, 182137, 720000000),
   (1035849, 10000000, 32779, 144000000),
   (259503, 2500000, 147577, 720000000),
   (1039959, 10000000, 132791, 720000000),
   (1041711, 10000000, 119497, 720000000),
   (208757, 2000000, 179159, 720000000),
   (1046149, 10000000, 161257, 720000000),
   (1048277, 10000000, 5807, 28800000),
   (65637, 625000, 26117, 144000000),
   (210383, 2000000, 117527, 720000000),
   (263489, 2500000, 176377, 720000000),
   (1056283, 10000000, 158711, 720000000),
   (1058377, 10000000, 5713, 28800000),
   (1060261, 10000000, 128471, 720000000),
   (265623, 2500000, 192793, 720000000),
   (266259, 2500000, 173543, 720000000),
   (42693, 400000, 156073, 720000000),
   (213877, 2000000, 140567, 720000000),
   (1071239, 10000000, 126409, 720000000),
   (536717, 5000000, 189671, 720000000),
   (1075937, 10000000, 170761, 720000000),
   (107819, 1000000, 153671, 720000000),
   (1080217, 10000000, 138217, 720000000),
   (1082041, 10000000, 124439, 720000000),
   (1084201, 10000000, 186601, 720000000),
   (1086663, 10000000, 167927, 720000000),
   (1088879, 10000000, 151177, 720000000),
   (1090873, 10000000, 135959, 720000000),
   (546617, 5000000, 8161, 28800000),
   (547963, 5000000, 183623, 720000000),
   (1098349, 10000000, 165289, 720000000)]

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

end SquareCover.Layer.Side.Data.S54
