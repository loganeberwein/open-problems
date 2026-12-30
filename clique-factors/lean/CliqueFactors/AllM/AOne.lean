import CliqueFactors.Target5
import CliqueFactors.Three.State
import CliqueFactors.AllM.Insertion

/-!
# One accessible class is impossible, for any number of colours

Theorem U1 of `notes/UNIFORM-M.md`, with F1, F2 and U1.1–U1.5.

`n` is the number of colour classes (the `m - 1` of the notes), `k` their size (the `r` of the
notes) and `b = n - 1`. The high vertices are those of `H`, numbered by `ι` in `[2, n+1]`.
`BKT(·, n)` and `BKT(·, n - 1)` and the rooted statement for classes of size `k - 1` are
hypotheses; an induction on `m` and `r` is to discharge them.
-/

namespace CliqueFactors.AllM

open Finset Relation CliqueFactors CliqueFactors.Three
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z H V W : Finset α} {ι : α → ℕ} {c d : α → ℕ}
  {n k x0 i : ℕ}

/-- `BKT(·, q)` in the complement form, for every number of deficient vertices -/
def BKTq (α : Type*) (q : ℕ) : Prop :=
  ∀ (F : SimpleGraph α) (W : Finset α) (k : ℕ), W.card = k * q → Star F W q →
    ∃ c, Equit F W q k c

/-- the degree bounds: `d⁺(x_j) ≤ 2n+1-j` for `j ≤ n`, `d⁺(x_{n+1}) ≤ n+1`, others `≤ n` -/
structure Bounds (F : SimpleGraph α) (Y Z H : Finset α) (ι : α → ℕ) (n : ℕ) : Prop where
  idx : ∀ h ∈ H, ι h ∈ Icc 2 (n + 1)
  inj : Set.InjOn ι H
  high : ∀ v ∈ Y, v ∈ H → (ι v ≤ n → deg F Y v + (if v ∈ Z then 0 else 1) + ι v ≤ 2 * n + 1) ∧
    (ι v = n + 1 → deg F Y v + (if v ∈ Z then 0 else 1) ≤ n + 1)
  normal : ∀ v ∈ Y, v ∉ H → deg F Y v + (if v ∈ Z then 0 else 1) ≤ n

/-- the rooted statement for classes of size `k` -/
def Rooted (F : SimpleGraph α) (Z H : Finset α) (ι : α → ℕ) (n k : ℕ) : Prop :=
  ∀ (Y : Finset α) (c : α → ℕ) (x0 : ℕ), Z ⊆ Y → Bounds F Y Z H ι n → Rt F Y n k x0 c →
    Finish F Y Z n k

theorem deg_mono {U U' : Finset α} (h : U ⊆ U') (v : α) : deg F U v ≤ deg F U' v :=
  card_le_card (filter_subset_filter _ h)

theorem deg_split (h : V ⊆ Y) (v : α) : deg F (Y \ V) v + deg F V v = deg F Y v := by
  unfold deg
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_of_subset h]

theorem Bounds.mono {Y' : Finset α} (bd : Bounds F Y Z H ι n) (h : Y' ⊆ Y) :
    Bounds F Y' Z H ι n := by
  refine ⟨bd.idx, bd.inj, fun v hv hvH => ?_, fun v hv hvH => ?_⟩
  · have := deg_mono (F := F) h v
    have a := bd.high v (h hv) hvH
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have := a.1 hi; omega
    · have := a.2 hi; omega
  · have := deg_mono (F := F) h v
    have := bd.normal v (h hv) hvH
    omega

/-- a free colour for a vertex with fewer neighbours than colours -/
theorem free_colour {U : Finset α} {w : α} {b : ℕ} (d : α → ℕ) (h : deg F U w + 1 ≤ b) :
    ∃ t < b, ∀ v ∈ U, F.Adj w v → d v ≠ t := by
  have c : ((U.filter (F.Adj w)).image d).card < (range b).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨t, ht, hn⟩ := exists_mem_notMem_of_card_lt_card c
  exact ⟨t, mem_range.1 ht, fun v hv ha e => hn (mem_image.2 ⟨v, mem_filter.2 ⟨hv, ha⟩, e⟩)⟩

/-! ### Gluing an independent class to a colouring of the rest -/

/-- the `t`-th colour other than `i` -/
def skip (i t : ℕ) : ℕ := if t < i then t else t + 1

theorem skip_ne (i t : ℕ) : skip i t ≠ i := by
  unfold skip; split_ifs <;> omega

theorem skip_inj {i s t : ℕ} (h : skip i s = skip i t) : s = t := by
  unfold skip at h; split_ifs at h <;> omega

theorem skip_lt {t : ℕ} (hi : i < n) (ht : t < n - 1) : skip i t < n := by
  unfold skip; split_ifs <;> omega

theorem eq_skip {j : ℕ} (hi : i < n) (hj : j < n) (hne : j ≠ i) : ∃ t < n - 1, skip i t = j := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j, by omega, if_pos h⟩
  · refine ⟨j - 1, by omega, ?_⟩
    unfold skip; split_ifs <;> omega

noncomputable def glue (V : Finset α) (i : ℕ) (d : α → ℕ) : α → ℕ :=
  fun v => if v ∈ V then i else skip i (d v)

theorem glue_cls_self (h : V ⊆ Y) : cls Y (glue V i d) i = V := by
  ext v
  rw [mem_cls]
  unfold glue
  by_cases hv : v ∈ V
  · simp [hv, h hv]
  · simp [hv, skip_ne]

theorem glue_cls_skip (t : ℕ) : cls Y (glue V i d) (skip i t) = cls (Y \ V) d t := by
  ext v
  rw [mem_cls, mem_cls, mem_sdiff]
  unfold glue
  by_cases hv : v ∈ V
  · simp [hv, (skip_ne i t).symm]
  · simp only [hv, if_false, not_false_eq_true, and_true]
    exact and_congr_right fun _ => ⟨skip_inj, fun e => e ▸ rfl⟩

theorem glue_proper (ind : ∀ a ∈ V, ∀ b ∈ V, ¬ F.Adj a b) (hd : Proper F (Y \ V) d) :
    Proper F Y (glue V i d) := by
  intro a ha b hb hab e
  unfold glue at e
  by_cases haV : a ∈ V <;> by_cases hbV : b ∈ V
  · exact ind a haV b hbV hab
  · rw [if_pos haV, if_neg hbV] at e
    exact skip_ne _ _ e.symm
  · rw [if_neg haV, if_pos hbV] at e
    exact skip_ne _ _ e
  · rw [if_neg haV, if_neg hbV] at e
    exact hd a (mem_sdiff.2 ⟨ha, haV⟩) b (mem_sdiff.2 ⟨hb, hbV⟩) hab (skip_inj e)

theorem glue_lt (hi : i < n) (hd : ∀ v ∈ Y \ V, d v < n - 1) : ∀ v ∈ Y, glue V i d v < n := by
  intro v hv
  unfold glue
  split_ifs with h
  · exact hi
  · exact skip_lt hi (hd v (mem_sdiff.2 ⟨hv, h⟩))

theorem rt_glue {t0 : ℕ} (hV : V ⊆ Y) (ind : ∀ a ∈ V, ∀ b ∈ V, ¬ F.Adj a b) (hi : i < n)
    (hlt : ∀ v ∈ Y \ V, d v < n - 1) (hd : Proper F (Y \ V) d) (ht0 : t0 < n - 1)
    (cV : V.card = k) (cd : ∀ t < n - 1, (cls (Y \ V) d t).card = k + if t = t0 then 1 else 0) :
    Rt F Y n k (skip i t0) (glue V i d) := by
  refine ⟨glue_lt hi hlt, glue_proper ind hd, skip_lt hi ht0, fun j hj => ?_⟩
  by_cases hji : j = i
  · rw [hji, glue_cls_self hV, if_neg (skip_ne i t0).symm, cV, add_zero]
  obtain ⟨t, ht, rfl⟩ := eq_skip hi hj hji
  rw [glue_cls_skip, cd t ht]
  congr 1
  exact if_congr ⟨fun e => e ▸ rfl, skip_inj⟩ rfl rfl

theorem finish_glue {z0 : α} (hz0 : z0 ∈ Z) (hV : V ⊆ Y.erase z0)
    (ind : ∀ a ∈ V, ∀ b ∈ V, ¬ F.Adj a b) (hi : i < n)
    (hd : Equit F (Y.erase z0 \ V) (n - 1) k d) (cV : V.card = k) : Finish F Y Z n k := by
  refine ⟨z0, hz0, glue V i d, glue_lt hi hd.1, glue_proper ind hd.2.1, fun j hj => ?_⟩
  by_cases hji : j = i
  · rw [hji, glue_cls_self hV, cV]
  obtain ⟨t, ht, rfl⟩ := eq_skip hi hj hji
  rw [glue_cls_skip]
  exact hd.2.2 t ht

/-! ### States with one accessible class -/

/-- a state whose only accessible class is `i`, where no state has two, and nothing finishes -/
structure One (F : SimpleGraph α) (Y Z : Finset α) (n k : ℕ) (c : α → ℕ) (x0 i : ℕ) : Prop where
  st : Rt F Y n k x0 c
  sub : Z ⊆ Y
  ne : Z.Nonempty
  nf : ¬ Finish F Y Z n k
  ac : Ac F Y Z c n = {i}
  max : ∀ (c' : α → ℕ) (x : ℕ), Rt F Y n k x c' → (Ac F Y Z c' n).card ≤ 1

namespace One

variable (h : One F Y Z n k c x0 i)
include h

theorem mem : i ∈ Ac F Y Z c n := by rw [h.ac]; exact mem_singleton_self i

theorem lt : i < n := (mem_ac.1 h.mem).1

theorem card_V : (cls Y c i).card = k := h.st.card_ac h.nf h.mem

theorem bk : Bk Y c (Ac F Y Z c n) = Y \ cls Y c i := by
  ext v
  rw [mem_bk, h.ac, mem_sdiff, mem_cls, mem_singleton]
  tauto

theorem card_B : (Y \ cls Y c i).card = (n - 1) * k + 1 := by
  obtain ⟨q, _, hq, hc⟩ := h.st.card_bk h.nf
  rw [h.bk] at hc
  rw [h.ac, card_singleton] at hq
  rw [hc, show q = n - 1 by omega]

theorem Z_sub : Z ⊆ cls Y c i := by
  intro z hz
  by_contra hn
  have : z ∈ Bk Y c (Ac F Y Z c n) := by
    rw [h.bk]; exact mem_sdiff.2 ⟨h.sub hz, hn⟩
  exact h.st.bk_notZ this hz

theorem indep : ∀ a ∈ cls Y c i, ∀ b ∈ cls Y c i, ¬ F.Adj a b := fun a ha b hb hab =>
  h.st.prop a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 hab
    ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)

theorem k_pos : 1 ≤ k := by
  obtain ⟨z, hz⟩ := h.ne
  rw [← h.card_V]
  exact card_pos.2 ⟨z, h.Z_sub hz⟩

theorem hits {y : α} (hy : y ∈ Y \ cls Y c i) : 1 ≤ deg F (cls Y c i) y := by
  rw [← h.bk] at hy
  obtain ⟨w, hw, ha⟩ := h.st.hits hy h.mem
  exact card_pos.2 ⟨w, mem_filter.2 ⟨hw, ha⟩⟩

theorem solo_eq {y z : α} (hz : z ∈ cls Y c i) (hyz : F.Adj y z)
    (h1 : deg F (cls Y c i) y = 1) : ∀ w ∈ cls Y c i, F.Adj y w → w = z := by
  intro w hw ha
  obtain ⟨u, hu⟩ := card_eq_one.1 h1
  have a : w ∈ (cls Y c i).filter (F.Adj y) := mem_filter.2 ⟨hw, ha⟩
  have b : z ∈ (cls Y c i).filter (F.Adj y) := mem_filter.2 ⟨hz, hyz⟩
  rw [hu, mem_singleton] at a b
  rw [a, b]

/-- a vertex that is good is not solo at a vertex of `Z` -/
theorem not_solo_Z {y z : α} (hy : y ∈ Y \ cls Y c i) (hz : z ∈ cls Y c i) (hzZ : z ∈ Z)
    (hyz : F.Adj y z) (h1 : deg F (cls Y c i) y = 1)
    (hd : Equit F ((Y \ cls Y c i).erase y) (n - 1) k d) : False := by
  have hi := h.lt
  refine h.nf (h.st.exchange (q := n - 1) (i := i) (X := n) (y := y) (z := z) (d := d) ?_ ?_ ?_
    h.mem hz (h.solo_eq hz hyz h1) .refl (Or.inl ⟨rfl, hzZ⟩))
  · rw [h.ac, card_singleton]; omega
  · rw [h.bk]; exact hy
  · rw [h.bk]; exact hd

/-- the exchange of `z` with `y`, once `z` can be placed among the rest -/
theorem swap_core {y z : α} (hy : y ∈ Y \ cls Y c i) (hz : z ∈ cls Y c i) (hzZ : z ∉ Z)
    (hyz : F.Adj y z) (h1 : deg F (cls Y c i) y = 1)
    (place : ∃ w ∈ insert z ((Y \ cls Y c i).erase y), ∃ c1 : α → ℕ,
      (∀ v ∈ (insert z ((Y \ cls Y c i).erase y)).erase w, c1 v < n - 1) ∧
      Proper F ((insert z ((Y \ cls Y c i).erase y)).erase w) c1 ∧
      (∀ t < n - 1, (cls ((insert z ((Y \ cls Y c i).erase y)).erase w) c1 t).card = k) ∧
      ((∃ v ∈ insert y ((cls Y c i).erase z), F.Adj w v) →
        ∃ t < n - 1, ∀ v ∈ (insert z ((Y \ cls Y c i).erase y)).erase w, F.Adj w v → c1 v ≠ t)) :
    ∃ c' x, One F Y Z n k c' x i ∧ cls Y c' i = insert y ((cls Y c i).erase z) := by
  set V := cls Y c i with hV
  set W := insert z ((Y \ V).erase y) with hW
  set V' := insert y (V.erase z) with hV'
  have hVY : V ⊆ Y := filter_subset _ _
  obtain ⟨yY, yV⟩ := mem_sdiff.1 hy
  have zY := hVY hz
  have hV'Y : V' ⊆ Y := insert_subset yY ((erase_subset _ _).trans hVY)
  have zy : z ≠ y := fun e => yV (e ▸ hz)
  have compl : Y \ V' = W := by
    ext v
    simp only [hV', hW, mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨vY, hv⟩
      by_cases vz : v = z
      · exact Or.inl vz
      exact Or.inr ⟨fun e => hv (Or.inl e), vY, fun vV => hv (Or.inr ⟨vz, vV⟩)⟩
    · rintro (rfl | ⟨vy, vY, vV⟩)
      · exact ⟨zY, fun e => e.elim zy fun e => e.1 rfl⟩
      · exact ⟨vY, fun e => e.elim vy fun e => vV e.2⟩
  have ind' : ∀ a ∈ V', ∀ b ∈ V', ¬ F.Adj a b := by
    intro a ha b hb hab
    have solo := h.solo_eq hz hyz h1
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · obtain ⟨e, m⟩ := mem_erase.1 hb'
      exact e (solo b m (ha' ▸ hab))
    · obtain ⟨e, m⟩ := mem_erase.1 ha'
      exact e (solo a m (hb' ▸ hab.symm))
    · exact h.indep a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  have cV' : V'.card = k := by
    have : y ∉ V.erase z := fun m => yV (mem_of_mem_erase m)
    rw [hV', card_insert_of_notMem this, card_erase_add_one hz, h.card_V]
  obtain ⟨w, hw, c1, c1lt, c1p, c1c, c1free⟩ := place
  obtain ⟨z0, hz0⟩ := h.ne
  have z0V' : z0 ∈ V' :=
    mem_insert_of_mem (mem_erase.2 ⟨fun e => hzZ (e ▸ hz0), h.Z_sub hz0⟩)
  have wV' : w ∉ V' := (mem_sdiff.1 (compl ▸ hw : w ∈ Y \ V')).2
  have wY : w ∈ Y := (mem_sdiff.1 (compl ▸ hw : w ∈ Y \ V')).1
  by_cases hP : ∃ v ∈ V', F.Adj w v
  swap
  · -- `w` joins the new class, and a vertex of `Z` leaves it
    exfalso
    push Not at hP
    set U := (insert w V').erase z0 with hU
    have indU : ∀ a ∈ insert w V', ∀ b ∈ insert w V', ¬ F.Adj a b := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · exact hP b hb' (ha' ▸ hab)
      · exact hP a ha' (hb' ▸ hab.symm)
      · exact ind' a ha' b hb' hab
    have rest : Y.erase z0 \ U = W.erase w := by
      rw [← compl]
      ext v
      simp only [hU, mem_sdiff, mem_erase, mem_insert]
      constructor
      · rintro ⟨⟨v0, vY⟩, hv⟩
        exact ⟨fun e => hv ⟨v0, Or.inl e⟩, vY, fun m => hv ⟨v0, Or.inr m⟩⟩
      · rintro ⟨vw, vY, vV⟩
        exact ⟨⟨fun e => vV (e ▸ z0V'), vY⟩, fun m => m.2.elim vw vV⟩
    have cU : U.card = k := by
      have a := card_erase_add_one (mem_insert_of_mem z0V' : z0 ∈ insert w V')
      rw [card_insert_of_notMem wV', ← hU, cV'] at a
      omega
    refine h.nf (finish_glue (V := U) (i := i) (d := c1) hz0 ?_
      (fun a ha b hb => indU a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) h.lt ?_ cU)
    · intro v hv
      obtain ⟨v0, m⟩ := mem_erase.1 hv
      exact mem_erase.2 ⟨v0, insert_subset wY hV'Y m⟩
    · rw [rest]; exact ⟨c1lt, c1p, c1c⟩
  -- `w` takes a free colour: a new state
  obtain ⟨t, ht, hfree⟩ := c1free hP
  set d' := Function.update c1 w t with hd'
  have dw : d' w = t := Function.update_self _ _ _
  have dn : ∀ v, v ≠ w → d' v = c1 v := fun v hv => Function.update_of_ne hv _ _
  have d'lt : ∀ v ∈ W, d' v < n - 1 := by
    intro v hv
    by_cases e : v = w
    · rw [e, dw]; exact ht
    · rw [dn v e]; exact c1lt v (mem_erase.2 ⟨e, hv⟩)
  have d'p : Proper F W d' := by
    intro a ha b hb hab
    by_cases ea : a = w
    · have eb : b ≠ w := fun e => hab.ne (ea.trans e.symm)
      rw [ea, dw, dn b eb]
      exact (hfree b (mem_erase.2 ⟨eb, hb⟩) (ea ▸ hab)).symm
    by_cases eb : b = w
    · rw [eb, dw, dn a ea]
      exact hfree a (mem_erase.2 ⟨ea, ha⟩) (eb ▸ hab.symm)
    rw [dn a ea, dn b eb]
    exact c1p a (mem_erase.2 ⟨ea, ha⟩) b (mem_erase.2 ⟨eb, hb⟩) hab
  have d'c : ∀ s < n - 1, (cls W d' s).card = k + if s = t then 1 else 0 := by
    intro s hs
    by_cases e : s = t
    · have : cls W d' s = insert w (cls (W.erase w) c1 s) := by
        ext v
        rw [mem_insert, mem_cls, mem_cls, mem_erase]
        by_cases ev : v = w
        · rw [ev]; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hw, dw.trans e.symm⟩⟩
        · rw [dn v ev]; simp [ev]
      have nm : w ∉ cls (W.erase w) c1 s := fun m => (mem_erase.1 (mem_cls.1 m).1).1 rfl
      rw [this, card_insert_of_notMem nm, c1c s hs, if_pos e]
    · have : cls W d' s = cls (W.erase w) c1 s := by
        ext v
        rw [mem_cls, mem_cls, mem_erase]
        by_cases ev : v = w
        · rw [ev, dw]; simp [Ne.symm e]
        · rw [dn v ev]; simp [ev]
      rw [this, c1c s hs, if_neg e, add_zero]
  have new : Rt F Y n k (skip i t) (glue V' i d') :=
    rt_glue hV'Y ind' h.lt (compl ▸ d'lt) (compl ▸ d'p) ht cV' (compl ▸ d'c)
  have clsV' : cls Y (glue V' i d') i = V' := glue_cls_self hV'Y
  have acc : i ∈ Ac F Y Z (glue V' i d') n :=
    mem_ac.2 ⟨h.lt, .single ⟨h.lt, Or.inl ⟨rfl, z0, clsV'.symm ▸ z0V', hz0⟩⟩⟩
  have ac' : Ac F Y Z (glue V' i d') n = {i} := by
    have le := h.max _ _ new
    refine eq_singleton_iff_unique_mem.2 ⟨acc, fun j hj => ?_⟩
    exact card_le_one.1 le j hj i acc
  exact ⟨_, _, ⟨new, h.sub, h.ne, h.nf, ac', h.max⟩, clsV'⟩

/-- the exchange, with the insertion lemma or a free class -/
theorem swap (bd : Bounds F Y Z H ι n) {y z : α} (hy : y ∈ Y \ cls Y c i) (hz : z ∈ cls Y c i)
    (hzZ : z ∉ Z) (hyz : F.Adj y z) (h1 : deg F (cls Y c i) y = 1)
    (hd : Equit F ((Y \ cls Y c i).erase y) (n - 1) k d)
    (room : (∃ j ∈ Icc 2 (n + 1), ∀ v ∈ insert z ((Y \ cls Y c i).erase y), v ∈ H → ι v ≠ j) ∨
      deg F ((Y \ cls Y c i).erase y) z + 1 ≤ n - 1) :
    ∃ c' x, One F Y Z n k c' x i ∧ cls Y c' i = insert y ((cls Y c i).erase z) := by
  refine h.swap_core hy hz hzZ hyz h1 ?_
  set V := cls Y c i with hV
  set W := insert z ((Y \ V).erase y) with hW
  set V' := insert y (V.erase z) with hV'
  obtain ⟨yY, yV⟩ := mem_sdiff.1 hy
  have zB : z ∉ (Y \ V).erase y := fun m => (mem_sdiff.1 (mem_of_mem_erase m)).2 hz
  have We : W.erase z = (Y \ V).erase y := by rw [hW, erase_insert zB]
  have zW : z ∈ W := mem_insert_self _ _
  rcases room with gap | free
  swap
  · refine ⟨z, zW, d, We.symm ▸ hd.1, We.symm ▸ hd.2.1, We.symm ▸ hd.2.2, fun _ => ?_⟩
    rw [We]; exact free_colour d free
  have hVY : V ⊆ Y := filter_subset _ _
  have WY : W ⊆ Y :=
    insert_subset (hVY hz) ((erase_subset _ _).trans sdiff_subset)
  have disj : ∀ v ∈ V', v ∉ W := by
    intro v hv hvW
    rcases mem_insert.1 hv with e | m
    · rcases mem_insert.1 hvW with e' | m'
      · exact yV (e.symm.trans e' ▸ hz)
      · exact (mem_erase.1 m').1 e
    · obtain ⟨vz, vV⟩ := mem_erase.1 m
      rcases mem_insert.1 hvW with e' | m'
      · exact vz e'
      · exact (mem_sdiff.1 (mem_of_mem_erase m')).2 vV
  have WZ : ∀ w ∈ W, w ∉ Z := by
    intro w hw wZ
    rcases mem_insert.1 hw with e | m
    · exact hzZ (e ▸ wZ)
    · exact (mem_sdiff.1 (mem_of_mem_erase m)).2 (h.Z_sub wZ)
  have small : ∀ w ∈ W, (∃ v ∈ V', F.Adj w v) →
      Small F W (H.filter (· ∈ W)) ι (n - 1) (n + 1) w := by
    rintro w hw ⟨v, hv, ha⟩
    have wY := WY hw
    have drop : deg F W w + 1 ≤ deg F Y w := by
      have vY : v ∈ Y := insert_subset yY ((erase_subset _ _).trans hVY) hv
      have s : W ⊆ Y.erase v := fun u hu =>
        mem_erase.2 ⟨fun e => disj v hv (e ▸ hu), WY hu⟩
      have a := deg_mono (F := F) s w
      have : deg F (Y.erase v) w + 1 = deg F Y w := by
        unfold deg
        rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨vY, ha⟩)]
      omega
    have nZ : (if w ∈ Z then 0 else 1) = 1 := if_neg (WZ w hw)
    have mH : w ∈ H.filter (· ∈ W) ↔ w ∈ H := by
      rw [mem_filter]; exact and_iff_left hw
    refine ⟨fun wH => ?_, fun wH => ?_⟩
    · have wH' := mH.1 wH
      have a := bd.high w wY wH'
      refine ⟨fun lt => ?_, fun eq => ?_⟩
      · have := a.1 (by omega); omega
      · have := a.2 eq; omega
    · have := bd.normal w wY fun m => wH (mH.2 m)
      omega
  have n1 : 1 ≤ n := by have := h.lt; omega
  obtain ⟨w, hw, c1, c1lt, c1p, c1c, -, c1free⟩ := insertion (F := F) (W := W)
    (H := H.filter (· ∈ W)) (ι := ι) (P := fun w => ∃ v ∈ V', F.Adj w v) (b := n - 1)
    (m := n + 1) (by omega) (fun v hv => bd.idx v (mem_filter.1 hv).1)
    (bd.inj.mono fun v hv => (mem_filter.1 hv).1)
    (by
      obtain ⟨j, hj, hn⟩ := gap
      exact ⟨j, hj, fun v hv => hn v (mem_filter.1 hv).2 (mem_filter.1 hv).1⟩)
    small zW d (We.symm ▸ hd.1) (We.symm ▸ hd.2.1)
  refine ⟨w, hw, c1, c1lt, c1p, fun t ht => ?_, c1free⟩
  rw [c1c t, We]
  exact hd.2.2 t ht

/-- after an exchange, a second solo vertex that misses the first has no neighbour -/
theorem no_second {y y' z : α} {c' : α → ℕ} {x : ℕ} (h' : One F Y Z n k c' x i)
    (e : cls Y c' i = insert y ((cls Y c i).erase z)) (hy' : y' ∈ Y \ cls Y c i)
    (hz : z ∈ cls Y c i) (ha : F.Adj y' z) (h1 : deg F (cls Y c i) y' = 1) (ne : y' ≠ y)
    (na : ¬ F.Adj y y') : False := by
  obtain ⟨y'Y, y'V⟩ := mem_sdiff.1 hy'
  have mem : y' ∈ Y \ cls Y c' i := by
    rw [e]
    refine mem_sdiff.2 ⟨y'Y, fun m => ?_⟩
    rcases mem_insert.1 m with m | m
    exacts [ne m, y'V (mem_of_mem_erase m)]
  obtain ⟨u, hu⟩ := card_pos.1 (h'.hits mem)
  obtain ⟨um, ua⟩ := mem_filter.1 hu
  rw [e] at um
  rcases mem_insert.1 um with m | m
  · exact na (m ▸ ua.symm)
  · obtain ⟨uz, uV⟩ := mem_erase.1 m
    exact uz (h.solo_eq hz ha h1 u uV ua)

end One

/-! ### F1 and F2 -/

/-- a vertex of `Z` can be deleted if it alone can have a smaller number than the others in `Z` -/
theorem finish_delete (bd : Bounds F Y Z H ι n) (bkt : BKTq α n) (cY : Y.card = k * n + 1)
    (sub : Z ⊆ Y) {z0 : α} (hz0 : z0 ∈ Z)
    (hnorm : ∀ v ∈ Y.erase z0, v ∉ H → v ∉ Z)
    (hZ : ∀ v ∈ Y.erase z0, v ∈ Z → v ∈ H → z0 ∈ H ∧ ι z0 < ι v ∧ ι v ≤ n) : Finish F Y Z n k := by
  set W := Y.erase z0 with hW
  have cW : W.card = k * n := by
    rw [hW, card_erase_of_mem (sub hz0)]; omega
  have le : ∀ v, deg F W v ≤ deg F Y v := fun v => deg_mono (erase_subset _ _) v
  have nrm : ∀ v ∈ W, v ∉ H → deg F W v + 1 ≤ n := by
    intro v hv vH
    have a := bd.normal v (mem_of_mem_erase hv) vH
    rw [if_neg (hnorm v hv vH)] at a
    have := le v
    omega
  have idx : ∀ U : Finset α, U ⊆ H → (U.image ι).card = U.card := fun U hU =>
    card_image_of_injOn (bd.inj.mono fun v hv => hU hv)
  obtain ⟨d, hd⟩ := bkt F W k cW (by
    refine ⟨fun l l1 ln => ?_, ?_⟩
    · set U := W.filter fun v => 2 * n - l ≤ deg F W v with hU
      have each : ∀ v ∈ U, v ∈ H ∧ 2 ≤ ι v ∧ ι v ≤ l + 1 ∧
          (ι v = l + 1 → z0 ∈ H ∧ ι z0 < ι v) := by
        intro v hv
        obtain ⟨vW, big⟩ := mem_filter.1 hv
        have vY := mem_of_mem_erase vW
        have vH : v ∈ H := by
          by_contra vH
          have := nrm v vW vH
          omega
        have i2 := mem_Icc.1 (bd.idx v vH)
        have a := bd.high v vY vH
        have := le v
        have vn : ι v ≤ n := by
          by_contra hn
          have c2 := a.2 (by omega)
          by_cases vZ : v ∈ Z
          · exact hn (hZ v vW vZ vH).2.2
          · rw [if_neg vZ] at c2; omega
        have b := a.1 vn
        have b' : deg F W v + ι v ≤ 2 * n + 1 := by omega
        have low : ι v ≤ l + 1 := by omega
        refine ⟨vH, i2.1, low, fun e => ?_⟩
        by_cases vZ : v ∈ Z
        · exact ⟨(hZ v vW vZ vH).1, (hZ v vW vZ vH).2.1⟩
        · rw [if_neg vZ] at b; omega
      have UH : U ⊆ H := fun v hv => (each v hv).1
      rw [← idx U UH]
      by_cases hz : z0 ∈ H ∧ ι z0 ≤ l
      · have j2 := (mem_Icc.1 (bd.idx z0 hz.1)).1
        have : U.image ι ⊆ (Icc 2 (l + 1)).erase (ι z0) := fun j hj => by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
          obtain ⟨vH, a, b, -⟩ := each v hv
          refine mem_erase.2 ⟨fun e => ?_, mem_Icc.2 ⟨a, b⟩⟩
          have : v = z0 := bd.inj vH hz.1 e
          exact (mem_erase.1 (mem_filter.1 hv).1).1 this
        have := card_le_card this
        rw [card_erase_of_mem (mem_Icc.2 ⟨j2, by omega⟩), Nat.card_Icc] at this
        omega
      · have : U.image ι ⊆ Icc 2 l := fun j hj => by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
          obtain ⟨-, a, b, e⟩ := each v hv
          refine mem_Icc.2 ⟨a, ?_⟩
          by_contra hn
          obtain ⟨zH, zl⟩ := e (by omega)
          exact hz ⟨zH, by omega⟩
        have := card_le_card this
        rw [Nat.card_Icc] at this
        omega
    · set U := W.filter fun v => n ≤ deg F W v with hU
      have UH : U ⊆ H := fun v hv => by
        obtain ⟨vW, big⟩ := mem_filter.1 hv
        by_contra vH
        have := nrm v vW vH
        omega
      rw [← idx U UH]
      have : U.image ι ⊆ Icc 2 (n + 1) := fun j hj => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
        exact bd.idx v (UH hv)
      have := card_le_card this
      rw [Nat.card_Icc] at this
      omega)
  exact ⟨z0, hz0, d, hd⟩

end CliqueFactors.AllM
