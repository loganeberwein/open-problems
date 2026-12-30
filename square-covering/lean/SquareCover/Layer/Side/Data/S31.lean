import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S31

theorem a0 : check frOps (angleData 191719 5000000 28537 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 191907 5000000 25607 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 48019 1250000 4613 144000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 48057 1250000 20711 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 24051 625000 31129 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 385227 10000000 5611 144000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 385597 10000000 1009 28800000) = true := by decide +kernel
theorem a7 : check frOps (angleData 38593 1000000 22727 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 38623 1000000 20473 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 77317 2000000 30647 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 386989 10000000 27529 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 48419 1250000 24743 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 387679 10000000 4469 144000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 387973 10000000 19991 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 388321 10000000 30121 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 194359 5000000 27047 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 15563 400000 24361 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 97349 2500000 21863 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 24361 625000 32857 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 39021 1000000 29639 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 390601 10000000 5333 144000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 48869 1250000 23879 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 391267 10000000 21481 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 9791 250000 32231 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 196033 5000000 29113 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 7849 200000 26183 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 78559 2000000 23497 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 78621 2000000 21143 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 3074 78125 6341 144000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 393891 10000000 28631 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 98567 2500000 25657 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 394607 10000000 23159 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(191719, 5000000, 28537, 720000000),
   (191907, 5000000, 25607, 720000000),
   (48019, 1250000, 4613, 144000000),
   (48057, 1250000, 20711, 720000000),
   (24051, 625000, 31129, 720000000),
   (385227, 10000000, 5611, 144000000),
   (385597, 10000000, 1009, 28800000),
   (38593, 1000000, 22727, 720000000),
   (38623, 1000000, 20473, 720000000),
   (77317, 2000000, 30647, 720000000),
   (386989, 10000000, 27529, 720000000),
   (48419, 1250000, 24743, 720000000),
   (387679, 10000000, 4469, 144000000),
   (387973, 10000000, 19991, 720000000),
   (388321, 10000000, 30121, 720000000),
   (194359, 5000000, 27047, 720000000),
   (15563, 400000, 24361, 720000000),
   (97349, 2500000, 21863, 720000000),
   (24361, 625000, 32857, 720000000),
   (39021, 1000000, 29639, 720000000),
   (390601, 10000000, 5333, 144000000),
   (48869, 1250000, 23879, 720000000),
   (391267, 10000000, 21481, 720000000),
   (9791, 250000, 32231, 720000000),
   (196033, 5000000, 29113, 720000000),
   (7849, 200000, 26183, 720000000),
   (78559, 2000000, 23497, 720000000),
   (78621, 2000000, 21143, 720000000),
   (3074, 78125, 6341, 144000000),
   (393891, 10000000, 28631, 720000000),
   (98567, 2500000, 25657, 720000000),
   (394607, 10000000, 23159, 720000000)]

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

end SquareCover.Layer.Side.Data.S31
