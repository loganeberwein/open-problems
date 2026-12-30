import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S33

theorem a0 : check frOps (angleData 407277 10000000 1009 28800000) = true := by decide +kernel
theorem a1 : check frOps (angleData 40761 1000000 22727 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 102001 2500000 34009 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 408453 10000000 30647 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 408857 10000000 27529 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 20461 500000 24743 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 409547 10000000 4469 144000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 81987 2000000 33527 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 410377 10000000 30121 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 205387 5000000 27047 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 411131 10000000 24361 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 205777 5000000 36551 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 103009 2500000 32857 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 41247 1000000 29639 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 412861 10000000 5333 144000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 103303 2500000 23879 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 413627 10000000 35881 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 4141 100000 32231 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 207263 5000000 29113 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 41491 1000000 26183 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 83051 2000000 23497 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 415663 10000000 7051 144000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 3251 78125 6341 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 416547 10000000 28631 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 104231 2500000 25657 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 417263 10000000 23159 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 83533 2000000 34729 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 418123 10000000 31223 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 83707 2000000 5621 144000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 83781 2000000 1007 28800000) = true := by decide +kernel
theorem a30 : check frOps (angleData 419343 10000000 37897 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 419843 10000000 34103 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(407277, 10000000, 1009, 28800000),
   (40761, 1000000, 22727, 720000000),
   (102001, 2500000, 34009, 720000000),
   (408453, 10000000, 30647, 720000000),
   (408857, 10000000, 27529, 720000000),
   (20461, 500000, 24743, 720000000),
   (409547, 10000000, 4469, 144000000),
   (81987, 2000000, 33527, 720000000),
   (410377, 10000000, 30121, 720000000),
   (205387, 5000000, 27047, 720000000),
   (411131, 10000000, 24361, 720000000),
   (205777, 5000000, 36551, 720000000),
   (103009, 2500000, 32857, 720000000),
   (41247, 1000000, 29639, 720000000),
   (412861, 10000000, 5333, 144000000),
   (103303, 2500000, 23879, 720000000),
   (413627, 10000000, 35881, 720000000),
   (4141, 100000, 32231, 720000000),
   (207263, 5000000, 29113, 720000000),
   (41491, 1000000, 26183, 720000000),
   (83051, 2000000, 23497, 720000000),
   (415663, 10000000, 7051, 144000000),
   (3251, 78125, 6341, 144000000),
   (416547, 10000000, 28631, 720000000),
   (104231, 2500000, 25657, 720000000),
   (417263, 10000000, 23159, 720000000),
   (83533, 2000000, 34729, 720000000),
   (418123, 10000000, 31223, 720000000),
   (83707, 2000000, 5621, 144000000),
   (83781, 2000000, 1007, 28800000),
   (419343, 10000000, 37897, 720000000),
   (419843, 10000000, 34103, 720000000)]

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

end SquareCover.Layer.Side.Data.S33
