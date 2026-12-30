import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S44

theorem a0 : check frOps (angleData 152387 2500000 47759 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 610377 10000000 71617 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 305661 5000000 64463 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 153043 2500000 57937 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 612937 10000000 52223 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 613843 10000000 78241 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 153719 2500000 70511 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 307903 5000000 63409 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 308321 5000000 2279 28800000) = true := by decide +kernel
theorem a9 : check frOps (angleData 308697 5000000 51313 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 123657 2000000 76991 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 619301 10000000 69313 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 124043 2000000 62303 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 621037 10000000 11213 144000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 621777 10000000 10099 144000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 311327 5000000 75793 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 311827 5000000 68207 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 312277 5000000 61393 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 156341 2500000 55247 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 156523 2500000 9917 144000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 313477 5000000 74543 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 627937 10000000 67009 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 628821 10000000 60287 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 629617 10000000 54337 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 3941 62500 16291 144000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 126327 2000000 14669 144000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 316301 5000000 65903 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 4949 78125 59377 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 126851 2000000 427 5760000) = true := by decide +kernel
theorem a29 : check frOps (angleData 317591 5000000 80113 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 636239 10000000 14419 144000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 63719 1000000 64849 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(152387, 2500000, 47759, 720000000),
   (610377, 10000000, 71617, 720000000),
   (305661, 5000000, 64463, 720000000),
   (153043, 2500000, 57937, 720000000),
   (612937, 10000000, 52223, 720000000),
   (613843, 10000000, 78241, 720000000),
   (153719, 2500000, 70511, 720000000),
   (307903, 5000000, 63409, 720000000),
   (308321, 5000000, 2279, 28800000),
   (308697, 5000000, 51313, 720000000),
   (123657, 2000000, 76991, 720000000),
   (619301, 10000000, 69313, 720000000),
   (124043, 2000000, 62303, 720000000),
   (621037, 10000000, 11213, 144000000),
   (621777, 10000000, 10099, 144000000),
   (311327, 5000000, 75793, 720000000),
   (311827, 5000000, 68207, 720000000),
   (312277, 5000000, 61393, 720000000),
   (156341, 2500000, 55247, 720000000),
   (156523, 2500000, 9917, 144000000),
   (313477, 5000000, 74543, 720000000),
   (627937, 10000000, 67009, 720000000),
   (628821, 10000000, 60287, 720000000),
   (629617, 10000000, 54337, 720000000),
   (3941, 62500, 16291, 144000000),
   (126327, 2000000, 14669, 144000000),
   (316301, 5000000, 65903, 720000000),
   (4949, 78125, 59377, 720000000),
   (126851, 2000000, 427, 5760000),
   (317591, 5000000, 80113, 720000000),
   (636239, 10000000, 14419, 144000000),
   (63719, 1000000, 64849, 720000000)]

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

end SquareCover.Layer.Side.Data.S44
