import CliqueFactors.Three.Gap

/-!
# Three deficient vertices: minimal cuts

Sections 1.6 and 2.2 of `notes/T3-ALL-M-PROOF.md`.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

/-! ### Minimal cuts of a rooted digraph -/

section
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) (ρ : V)

/-- `v` has a path to the root `ρ` that stays in `S` -/
def Reach (S : Finset V) (v : V) : Prop := ReflTransGen (fun a b => R a b ∧ a ∈ S ∧ b ∈ S) v ρ

/-- the vertices of `P - U` that lose their path to the root when `U` is removed -/
noncomputable def cutSet (P : Finset V) (U : V) : Finset V :=
  (P.erase U).filter fun v => ¬ Reach R ρ (P.erase U) v

variable {R ρ}

omit [DecidableEq V] in
/-- a path inside `S` only visits vertices that reach the root -/
theorem Reach.restrict {S T : Finset V} {v : V} (h : Reach R ρ S v)
    (hT : ∀ w ∈ S, Reach R ρ S w → w ∈ T) : Reach R ρ T v := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbρ ih =>
    exact ih.head ⟨hab.1, hT a hab.2.1 (hbρ.head hab), hT b hab.2.2 hbρ⟩

/-- **1.6.** A connected rooted digraph with a non-empty cut has an inclusion-minimal one `D`,
cut off by `U`, inside it: the rest stays connected, removing one vertex of `D` leaves the graph
connected, and arcs from `D` go only to `D` and `U`. -/
theorem exists_min_cut {P : Finset V} (con : ∀ v ∈ P, Reach R ρ P v) {U' : V} (hU' : U' ∈ P)
    (ne : (cutSet R ρ P U').Nonempty) :
    ∃ U ∈ P, ∃ D, D ⊆ cutSet R ρ P U' ∧ D.Nonempty ∧ D ⊆ P ∧ U ∉ D ∧ ρ ∉ D ∧
      (∀ v ∈ P, v ∉ D → Reach R ρ (P \ D) v) ∧
      (∀ i ∈ D, ∀ v ∈ P, v ≠ i → Reach R ρ (P.erase i) v) ∧
      (∀ i ∈ D, ∀ j ∈ P, R i j → j ∈ D ∨ j = U) := by
  set good : Finset V := P.filter fun U =>
    (cutSet R ρ P U).Nonempty ∧ cutSet R ρ P U ⊆ cutSet R ρ P U' with hgood
  obtain ⟨U, hU, hmin⟩ := exists_min_image good (fun U => (cutSet R ρ P U).card)
    ⟨U', mem_filter.2 ⟨hU', ne, subset_rfl⟩⟩
  obtain ⟨hUP, hDne, hsub⟩ := mem_filter.1 hU
  set D := cutSet R ρ P U with hD
  have memD : ∀ v, v ∈ D ↔ (v ≠ U ∧ v ∈ P) ∧ ¬ Reach R ρ (P.erase U) v := fun v => by
    rw [hD, cutSet, mem_filter, mem_erase]
  have ρD : ρ ∉ D := fun h => ((memD ρ).1 h).2 .refl
  have UD : U ∉ D := fun h => ((memD U).1 h).1.1 rfl
  have DP : D ⊆ P := fun v hv => ((memD v).1 hv).1.2
  -- a path that avoids `U` avoids `D`
  have avoid : ∀ v, Reach R ρ (P.erase U) v → Reach R ρ (P \ D) v := fun v hv =>
    hv.restrict fun w hw hwr => mem_sdiff.2 ⟨mem_of_mem_erase hw, fun hwD => ((memD w).1 hwD).2 hwr⟩
  have thru : Reach R ρ (P \ D) U := by
    have key : ∀ v, Reach R ρ P v → Reach R ρ (P.erase U) v ∨ Reach R ρ (P \ D) U := by
      intro v hv
      induction hv using ReflTransGen.head_induction_on with
      | refl => exact Or.inl .refl
      | @head a b hab _ ih =>
        rcases ih with ih | ih
        · by_cases ha : a = U
          · subst ha
            by_cases hb : b = a
            · rw [hb] at ih
              rcases ReflTransGen.cases_head ih with e | ⟨d, hd, _⟩
              · exact Or.inr (e ▸ .refl)
              · exact absurd (mem_erase.1 hd.2.1).1 (fun h => h rfl)
            refine Or.inr ((avoid b ih).head ⟨hab.1, mem_sdiff.2 ⟨hab.2.1, UD⟩,
              mem_sdiff.2 ⟨hab.2.2, fun hbD => ((memD b).1 hbD).2 ih⟩⟩)
          by_cases hb : b = U
          · rcases ReflTransGen.cases_head ih with e | ⟨d, hd, _⟩
            · exact Or.inr (by rw [← hb, e]; exact .refl)
            · exact absurd hb (mem_erase.1 hd.2.1).1
          exact Or.inl (ih.head ⟨hab.1, mem_erase.2 ⟨ha, hab.2.1⟩, mem_erase.2 ⟨hb, hab.2.2⟩⟩)
        · exact Or.inr ih
    rcases key U (con U hUP) with h | h
    · rcases ReflTransGen.cases_head h with e | ⟨d, hd, _⟩
      · exact e ▸ .refl
      · exact absurd (mem_erase.1 hd.2.1).1 (fun h => h rfl)
    · exact h
  have rest : ∀ v ∈ P, v ∉ D → Reach R ρ (P \ D) v := by
    intro v hv hvD
    by_cases hvU : v = U
    · exact hvU ▸ thru
    exact avoid v (by_contra fun h => hvD ((memD v).2 ⟨⟨hvU, hv⟩, h⟩))
  refine ⟨U, hUP, D, hsub, hDne, DP, UD, ρD, rest, fun i hi v hv hvi => ?_, fun i hi j hj hij => ?_⟩
  · -- by minimality, removing `i` cuts nothing
    have iP := DP hi
    have out : ∀ w ∈ P, w ∉ D → Reach R ρ (P.erase i) w := fun w hw hwD =>
      rtg_mono (fun a b h => ⟨h.1,
        mem_erase.2 ⟨fun e => (mem_sdiff.1 h.2.1).2 (e ▸ hi), (mem_sdiff.1 h.2.1).1⟩,
        mem_erase.2 ⟨fun e => (mem_sdiff.1 h.2.2).2 (e ▸ hi), (mem_sdiff.1 h.2.2).1⟩⟩) (rest w hw hwD)
    have sub : cutSet R ρ P i ⊆ D.erase i := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_filter.1 hw
      obtain ⟨hwi, hwP⟩ := mem_erase.1 h1
      exact mem_erase.2 ⟨hwi, by_contra fun h => h2 (out w hwP h)⟩
    have empty : cutSet R ρ P i = ∅ := by
      by_contra h
      have hlt : (cutSet R ρ P i).card < D.card :=
        (card_le_card sub).trans_lt (card_erase_lt_of_mem hi)
      have : i ∈ good := mem_filter.2 ⟨iP, Finset.nonempty_iff_ne_empty.2 h,
        sub.trans ((erase_subset _ _).trans hsub)⟩
      exact absurd (hmin i this) (not_le.2 hlt)
    by_contra h
    have : v ∈ cutSet R ρ P i := mem_filter.2 ⟨mem_erase.2 ⟨hvi, hv⟩, h⟩
    rw [empty] at this
    exact notMem_empty _ this
  · by_contra h
    push Not at h
    have jr : Reach R ρ (P.erase U) j :=
      by_contra fun hn => h.1 ((memD j).2 ⟨⟨h.2, hj⟩, hn⟩)
    obtain ⟨⟨hiU, iP⟩, hin⟩ := (memD i).1 hi
    exact hin (jr.head ⟨hij, mem_erase.2 ⟨hiU, iP⟩, mem_erase.2 ⟨h.2, hj⟩⟩)

end

/-! ### The cuts of the accessible classes -/

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

/-- every accessible class has a path to the root through accessible classes -/
theorem ac_reach {v : ℕ} (hv : v ∈ insert m (Ac F Y Z c m)) :
    Reach (Rf F Y Z c m) m (insert m (Ac F Y Z c m)) v := by
  have key : ∀ w, ReflTransGen (Rf F Y Z c m) w m →
      Reach (Rf F Y Z c m) m (insert m (Ac F Y Z c m)) w := by
    intro w h
    induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbm ih =>
    have acc : ∀ w, w < m → ReflTransGen (Rf F Y Z c m) w m → w ∈ insert m (Ac F Y Z c m) :=
      fun w hw h => mem_insert_of_mem (mem_ac.2 ⟨hw, h⟩)
    refine ih.head ⟨hab, acc a hab.1 (hbm.head hab), ?_⟩
    rcases hab.2 with ⟨e, _⟩ | ⟨hb, _⟩
    · rw [e]; exact mem_insert_self _ _
    · exact acc b hb hbm
  rcases mem_insert.1 hv with e | hv'
  · rw [e]; exact .refl
  exact key v (mem_ac.1 hv').2

/-- **2.2.** Take a state with both high vertices accessible and with the most accessible classes.
A minimal cut of the accessible classes (with the root) consists of classes with a high vertex. -/
theorem Rt.star (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {x2 x3 : α}
    (hdeg : ∀ v ∈ Y, v ≠ x2 → v ≠ x3 → deg F Y v + (if v ∈ Z then 0 else 1) ≤ m)
    (h2 : x2 ∉ Bk Y c (Ac F Y Z c m)) (h3 : x3 ∉ Bk Y c (Ac F Y Z c m))
    (hmax : ∀ c' x0', Rt F Y m k x0' c' → x2 ∉ Bk Y c' (Ac F Y Z c' m) →
      x3 ∉ Bk Y c' (Ac F Y Z c' m) →
      (∃ j ∈ Ac F Y Z c' m, x2 ∉ cls Y c' j ∧ x3 ∉ cls Y c' j) →
      (Ac F Y Z c' m).card ≤ (Ac F Y Z c m).card)
    {U : ℕ} (hU : U ∈ insert m (Ac F Y Z c m)) {D0 : Finset ℕ}
    (DP : D0 ⊆ insert m (Ac F Y Z c m)) (UD : U ∉ D0) (mD : m ∉ D0)
    (rest : ∀ v ∈ insert m (Ac F Y Z c m), v ∉ D0 →
      Reach (Rf F Y Z c m) m (insert m (Ac F Y Z c m) \ D0) v)
    (conn : ∀ i ∈ D0, ∀ v ∈ insert m (Ac F Y Z c m), v ≠ i →
      Reach (Rf F Y Z c m) m ((insert m (Ac F Y Z c m)).erase i) v)
    (arcs : ∀ i ∈ D0, ∀ j ∈ insert m (Ac F Y Z c m), Rf F Y Z c m i j → j ∈ D0 ∨ j = U) :
    ∀ i ∈ D0, x2 ∈ cls Y c i ∨ x3 ∈ cls Y c i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0, hi02, hi03⟩ := hcon
  obtain ⟨q, hq1, hq, hB⟩ := h.card_bk hno
  set A := Ac F Y Z c m with hA
  set D := D0.filter fun i => x2 ∉ cls Y c i ∧ x3 ∉ cls Y c i with hDdef
  set H := D0.filter fun i => ¬ (x2 ∉ cls Y c i ∧ x3 ∉ cls Y c i) with hHdef
  have DH : D.card + H.card = D0.card := card_filter_add_card_filter_not _
  have inA : ∀ i ∈ D0, i ∈ A := fun i hi => by
    rcases mem_insert.1 (DP hi) with e | h
    · exact absurd (e ▸ hi) mD
    · exact h
  have DA : D ⊆ A := fun i hi => inA i (mem_filter.1 hi).1
  have Dne : D.Nonempty := ⟨i0, mem_filter.2 ⟨hi0, hi02, hi03⟩⟩
  have normal : ∀ i ∈ D, x2 ∉ cls Y c i ∧ x3 ∉ cls Y c i := fun i hi => (mem_filter.1 hi).2
  have toA : ∀ j ∈ A, j ∈ insert m A := fun j hj => mem_insert_of_mem hj
  have jm : ∀ j ∈ A, j ≠ m := fun j hj e => by
    have := (mem_ac.1 hj).1
    omega
  have avoid : ∀ i ∈ D, ∀ j ∈ A, j ≠ i → ReflTransGen (Rav F Y Z c m i) j m := by
    intro i hi j hj hji
    refine rtg_mono (fun a b h => ?_) (conn i (mem_filter.1 hi).1 j (toA j hj) hji)
    exact ⟨h.1, (mem_erase.1 h.2.1).1, (mem_erase.1 h.2.2).1⟩
  have miss : ∀ i ∈ D, ∀ z ∈ cls Y c i, ∀ j ∈ A, j ∉ D0 → j ≠ U → ∃ w ∈ cls Y c j, F.Adj z w := by
    intro i hi z hz j hj hjD hjU
    by_contra hw
    push Not at hw
    have hiD := (mem_filter.1 hi).1
    have arc : Rf F Y Z c m i j := ⟨(mem_ac.1 (DA hi)).1,
      Or.inr ⟨(mem_ac.1 hj).1, arc_iff.2 ⟨fun e => hjD (e ▸ hiD), z, hz, hw⟩⟩⟩
    rcases arcs i hiD j (toA j hj) arc with h | h
    exacts [hjD h, hjU h]
  have noZ : U ≠ m → ∀ i ∈ D, ∀ z ∈ cls Y c i, z ∉ Z := by
    intro hUm i hi z hz hzZ
    have hiD := (mem_filter.1 hi).1
    rcases arcs i hiD m (mem_insert_self _ _) ⟨(mem_ac.1 (DA hi)).1, Or.inl ⟨rfl, z, hz, hzZ⟩⟩
      with h | h
    exacts [mD h, hUm h.symm]
  -- the classes of `D0` with a high vertex are at most two
  have Hsub : H ⊆ {c x2, c x3} := by
    intro i hi
    have := (mem_filter.1 hi).2
    rw [mem_insert, mem_singleton]
    by_cases e : x2 ∈ cls Y c i
    · exact Or.inl (mem_cls.1 e).2.symm
    · exact Or.inr (mem_cls.1 (not_not.1 fun e' => this ⟨e, e'⟩)).2.symm
  have H2 : H.card ≤ 2 := (card_le_card Hsub).trans (card_le_two)
  have UH : U ∉ H := fun hh => UD (mem_filter.1 hh).1
  have Mc : (insert U H).card = H.card + 1 := card_insert_of_notMem UH
  by_cases gap : q ≤ D.card ∨ D.card + (insert U H).card ≤ q + 1
  · refine h.clean hno hq1 hq hB hdeg h2 h3 hmax DA Dne normal avoid ?_ ?_ gap
    · intro i hi z hz j hj hjD hjM
      rw [mem_insert, not_or] at hjM
      refine miss i hi z hz j hj (fun hj0 => ?_) hjM.1
      by_cases hn : x2 ∉ cls Y c j ∧ x3 ∉ cls Y c j
      · exact hjD (mem_filter.2 ⟨hj0, hn⟩)
      · exact hjM.2 (mem_filter.2 ⟨hj0, hn⟩)
    · intro hm
      exact noZ fun e => hm (by rw [e]; exact mem_insert_self _ _)
  · push Not at gap
    obtain ⟨g1, g2⟩ := gap
    have Hc : H.card = 2 := by omega
    have Dq : D.card + 1 = q := by omega
    have HE : H = {c x2, c x3} := eq_of_subset_of_card_le Hsub (by rw [Hc]; exact card_le_two)
    have ne23 : c x2 ≠ c x3 := fun e => by
      rw [HE, e] at Hc
      simp at Hc
    have W2H : c x2 ∈ H := by rw [HE]; exact mem_insert_self _ _
    have W3H : c x3 ∈ H := by rw [HE]; exact mem_insert_of_mem (mem_singleton_self _)
    have W2D0 := (mem_filter.1 W2H).1
    have W3D0 := (mem_filter.1 W3H).1
    have nD : ∀ j ∈ H, j ∉ D := fun j hj hjD => (mem_filter.1 hj).2 (mem_filter.1 hjD).2
    have split : ∀ a ∉ D0, a ∉ insert (c x2) (insert (c x3) D) := by
      intro a ha hh
      rcases mem_insert.1 hh with e | hh
      · exact ha (e ▸ W2D0)
      rcases mem_insert.1 hh with e | hh
      · exact ha (e ▸ W3D0)
      exact ha (mem_filter.1 hh).1
    refine h.gap hno hq hB hdeg h2 h3 DA Dne Dq normal (U := U) (inA _ W2D0) (inA _ W3D0) ne23
      (nD _ W2H) (nD _ W3H) (mem_insert.1 hU) (fun hUD => UD (mem_filter.1 hUD).1)
      (fun e => UD (e ▸ W2D0)) (fun e => UD (e ▸ W3D0)) ?_ ?_ noZ avoid
    · refine rtg_mono (fun a b h => ?_) (rest U hU UD)
      exact ⟨h.1, split a (mem_sdiff.1 h.2.1).2, split b (mem_sdiff.1 h.2.2).2⟩
    · intro i hi z hz j hj hjD hjU hj2 hj3
      refine miss i hi z hz j hj (fun hj0 => ?_) hjU
      by_cases hn : x2 ∉ cls Y c j ∧ x3 ∉ cls Y c j
      · exact hjD (mem_filter.2 ⟨hj0, hn⟩)
      · have : j ∈ H := mem_filter.2 ⟨hj0, hn⟩
        rw [HE, mem_insert, mem_singleton] at this
        rcases this with e | e
        exacts [hj2 e, hj3 e]

end CliqueFactors.Three
