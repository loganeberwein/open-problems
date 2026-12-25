import CliqueFactors.Final

/-!
# Two deficient vertices, part 1: connected sets of classes in a digraph

`Conn R r P`: every element of `P` has an `R`-path to `r` inside `P`.
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

/-- arcs of `R` with both ends in `P` -/
def Ins (R : ℕ → ℕ → Prop) (P : Finset ℕ) (a b : ℕ) : Prop := R a b ∧ a ∈ P ∧ b ∈ P

def Conn (R : ℕ → ℕ → Prop) (r : ℕ) (P : Finset ℕ) : Prop :=
  r ∈ P ∧ ∀ x ∈ P, ReflTransGen (Ins R P) x r

theorem Ins.mono {R : ℕ → ℕ → Prop} {P Q : Finset ℕ} (h : P ⊆ Q) {a b : ℕ} (hab : Ins R P a b) :
    Ins R Q a b := ⟨hab.1, h hab.2.1, h hab.2.2⟩

/-- the elements of `P.erase U` with a path to `r` inside `P.erase U` -/
noncomputable def Rem (R : ℕ → ℕ → Prop) (r : ℕ) (P : Finset ℕ) (U : ℕ) : Finset ℕ :=
  (P.erase U).filter fun x => ReflTransGen (Ins R (P.erase U)) x r

variable {R : ℕ → ℕ → Prop} {r : ℕ} {P : Finset ℕ}

theorem mem_rem {U x : ℕ} :
    x ∈ Rem R r P U ↔ (x ≠ U ∧ x ∈ P) ∧ ReflTransGen (Ins R (P.erase U)) x r := by
  rw [Rem, mem_filter, mem_erase]

theorem rem_subset {U : ℕ} : Rem R r P U ⊆ P := fun _ hx => (mem_rem.1 hx).1.2

theorem rem_conn {U : ℕ} (hr : r ∈ P) (hU : U ≠ r) : Conn R r (Rem R r P U) := by
  refine ⟨mem_rem.2 ⟨⟨hU.symm, hr⟩, .refl⟩, fun x hx => ?_⟩
  obtain ⟨-, h⟩ := mem_rem.1 hx
  clear hx
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hb ih =>
    refine ih.head ⟨hab.1, mem_rem.2 ⟨mem_erase.1 hab.2.1, hb.head hab⟩,
      mem_rem.2 ⟨mem_erase.1 hab.2.2, hb⟩⟩

theorem rem_closed {U a b : ℕ} (ha : a ∈ P) (haU : a ≠ U) (hb : b ∈ Rem R r P U) (hab : R a b) :
    a ∈ Rem R r P U := by
  obtain ⟨h1, h2⟩ := mem_rem.1 hb
  exact mem_rem.2 ⟨⟨haU, ha⟩, h2.head ⟨hab, mem_erase.2 ⟨haU, ha⟩, mem_erase.2 h1⟩⟩

/-- an element other than the root has an arc into the part that avoids it -/
theorem exists_out (hP : Conn R r P) {U : ℕ} (hU : U ∈ P) (hUr : U ≠ r) :
    ∃ X ∈ Rem R r P U, R U X := by
  obtain ⟨s, hs⟩ := RA.of_reach (hP.2 U hU)
  cases hs with
  | root => exact absurd rfl hUr
  | @step s' _ j hij hn h =>
    refine ⟨j, mem_rem.2 ⟨⟨fun e => hn (e ▸ h.start_mem), hij.2.2⟩, ?_⟩, hij.1⟩
    have h' : RA (Ins R (P.erase U)) r s' j := h.congr fun x hx y hy _ hxy =>
      ⟨hxy.1, mem_erase.2 ⟨fun e => hn (e ▸ hx), hxy.2.1⟩,
        mem_erase.2 ⟨fun e => hn (e ▸ hy), hxy.2.2⟩⟩
    exact h'.reach j h'.start_mem

theorem conn_erase_iff {U : ℕ} (hr : r ∈ P) (hU : U ≠ r) :
    Conn R r (P.erase U) ↔ P.erase U ⊆ Rem R r P U :=
  ⟨fun h _ hx => mem_rem.2 ⟨mem_erase.1 hx, h.2 _ hx⟩,
    fun h => ⟨mem_erase.2 ⟨hU.symm, hr⟩, fun x hx => (mem_rem.1 (h hx)).2⟩⟩

/-- the classes cut off by `U` -/
noncomputable def Cut (R : ℕ → ℕ → Prop) (r : ℕ) (P : Finset ℕ) (U : ℕ) : Finset ℕ :=
  (P.erase U).filter fun x => ¬ ReflTransGen (Ins R (P.erase U)) x r

theorem mem_cut {U x : ℕ} :
    x ∈ Cut R r P U ↔ (x ≠ U ∧ x ∈ P) ∧ ¬ ReflTransGen (Ins R (P.erase U)) x r := by
  rw [Cut, mem_filter, mem_erase]

/-- a smallest non-empty cut consists of removable classes -/
theorem min_cut (hP : Conn R r P) (w0 : ℕ)
    (hex : ∃ U ∈ P, (Cut R r P U).Nonempty ∧ w0 ∉ Cut R r P U) :
    ∃ U ∈ P, ∃ D ⊆ P, D.Nonempty ∧ U ∉ D ∧ w0 ∉ D ∧ (∀ i ∈ D, i ≠ r ∧ Conn R r (P.erase i)) ∧
      ∀ i ∈ D, ∀ X ∈ P, X ≠ U → X ∉ D → ¬ R i X := by
  obtain ⟨U, hU, hmin⟩ := exists_min_image
    (P.filter fun U => (Cut R r P U).Nonempty ∧ w0 ∉ Cut R r P U) (fun U => (Cut R r P U).card)
    (by obtain ⟨U, h1, h2⟩ := hex; exact ⟨U, mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hUP, hne, hw0⟩ := mem_filter.1 hU
  have cutr : ∀ i ∈ Cut R r P U, i ≠ r := fun i hi e => (mem_cut.1 hi).2 (e ▸ .refl)
  -- everything outside the cut reaches `r` outside the cut
  have out : ∀ x, ReflTransGen (Ins R (P.erase U)) x r →
      ReflTransGen (Ins R (P \ Cut R r P U)) x r := by
    intro x h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab hb ih =>
      refine ih.head ⟨hab.1, mem_sdiff.2 ⟨(mem_erase.1 hab.2.1).2, fun h => ?_⟩,
        mem_sdiff.2 ⟨(mem_erase.1 hab.2.2).2, fun h => ?_⟩⟩
      · exact (mem_cut.1 h).2 (hb.head hab)
      · exact (mem_cut.1 h).2 hb
  have UnD : U ∉ Cut R r P U := fun h => (mem_cut.1 h).1.1 rfl
  have out' : ∀ x ∈ P, x ∉ Cut R r P U → ReflTransGen (Ins R (P \ Cut R r P U)) x r := by
    intro x hx hxD
    by_cases hxU : x = U
    · by_cases hUr : U = r
      · rw [hxU, hUr]
      obtain ⟨X, hX, hUX⟩ := exists_out hP hUP hUr
      obtain ⟨h1, h2⟩ := mem_rem.1 hX
      rw [hxU]
      exact (out X h2).head ⟨hUX, mem_sdiff.2 ⟨hUP, UnD⟩,
        mem_sdiff.2 ⟨h1.2, fun h => (mem_cut.1 h).2 h2⟩⟩
    · exact out x (by_contra fun h => hxD (mem_cut.2 ⟨⟨hxU, hx⟩, h⟩))
  refine ⟨U, hUP, Cut R r P U, fun x hx => (mem_cut.1 hx).1.2, hne, UnD, hw0, ?_, ?_⟩
  · intro i hi
    refine ⟨cutr i hi, mem_erase.2 ⟨(cutr i hi).symm, hP.1⟩, fun x hx => ?_⟩
    obtain ⟨hxi, hxP⟩ := mem_erase.1 hx
    have base : ∀ y ∈ P, y ∉ Cut R r P U → ReflTransGen (Ins R (P.erase i)) y r :=
      fun y hy hyD => rtg_mono (fun _ _ h => h.mono fun z hz => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
        exact mem_erase.2 ⟨fun e => h2 (e ▸ hi), h1⟩) (out' y hy hyD)
    have hsub : Cut R r P i ⊆ (Cut R r P U).erase i := by
      intro y hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cut.1 hy
      exact mem_erase.2 ⟨h1, by_contra fun h => h3 (base y h2 h)⟩
    by_contra hcon
    have hy : x ∈ Cut R r P i := mem_cut.2 ⟨⟨hxi, hxP⟩, hcon⟩
    have h1 := hmin i (mem_filter.2 ⟨(mem_cut.1 hi).1.2, ⟨x, hy⟩,
      fun h => hw0 (mem_of_mem_erase (hsub h))⟩)
    have h2 := card_le_card hsub
    rw [card_erase_of_mem hi] at h2
    have := card_pos.2 ⟨i, hi⟩
    omega
  · intro i hi X hX hXU hXD hiX
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cut.1 hi
    have hXr : ReflTransGen (Ins R (P.erase U)) X r :=
      by_contra fun h => hXD (mem_cut.2 ⟨⟨hXU, hX⟩, h⟩)
    exact h3 (hXr.head ⟨hiX, mem_erase.2 ⟨h1, h2⟩, mem_erase.2 ⟨hXU, hX⟩⟩)

theorem cut_root (hP : Conn R r P) (h2 : 2 ≤ P.card) :
    ∃ U ∈ P, (Cut R r P U).Nonempty ∧ r ∉ Cut R r P U := by
  refine ⟨r, hP.1, ?_, fun h => (mem_cut.1 h).1.1 rfl⟩
  have : (P.erase r).Nonempty := by
    rw [← card_pos, card_erase_of_mem hP.1]; omega
  obtain ⟨i, hi⟩ := this
  obtain ⟨hir, hiP⟩ := mem_erase.1 hi
  refine ⟨i, mem_cut.2 ⟨⟨hir, hiP⟩, fun h => ?_⟩⟩
  rcases ReflTransGen.cases_tail h with h | ⟨j, _, h⟩
  · exact hir h.symm
  · exact (mem_erase.1 h.2.2).1 rfl

theorem cut_of_not_conn (hr : r ∈ P) {U : ℕ} (hU : U ∈ P) (hUr : U ≠ r)
    (h : ¬ Conn R r (P.erase U)) :
    ∃ U' ∈ P, (Cut R r P U').Nonempty ∧ U ∉ Cut R r P U' := by
  refine ⟨U, hU, ?_, fun h => (mem_cut.1 h).1.1 rfl⟩
  by_contra hne
  refine h ⟨mem_erase.2 ⟨hUr.symm, hr⟩, fun x hx => by_contra fun hx' => hne ⟨x, ?_⟩⟩
  exact mem_cut.2 ⟨mem_erase.1 hx, hx'⟩

/-- `Conn` only depends on the arcs inside the set -/
theorem Conn.congr {R' : ℕ → ℕ → Prop} (h : Conn R r P)
    (hR : ∀ a ∈ P, ∀ b ∈ P, R a b → R' a b) : Conn R' r P :=
  ⟨h.1, fun x hx => rtg_mono (fun a b h => ⟨hR a h.2.1 b h.2.2 h.1, h.2⟩) (h.2 x hx)⟩

theorem conn_insert {i X : ℕ} (h : Conn R r P) (hX : X ∈ P) (hi : R i X) :
    Conn R r (insert i P) := by
  have key : ∀ x ∈ P, ReflTransGen (Ins R (insert i P)) x r := fun x hx =>
    rtg_mono (fun a b h => h.mono (subset_insert _ _)) (h.2 x hx)
  refine ⟨mem_insert_of_mem h.1, fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact (key X hX).head ⟨hi, mem_insert_self _ _, mem_insert_of_mem hX⟩
  · exact key x hx

end CliqueFactors
