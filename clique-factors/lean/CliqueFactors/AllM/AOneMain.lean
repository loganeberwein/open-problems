import CliqueFactors.AllM.AOne
import Mathlib.Tactic.LinearCombination

/-!
# Theorem U1: no counterexample has exactly one accessible class

U1.1–U1.5 of `notes/UNIFORM-M.md`; the notes' `m ≥ 5` is `4 ≤ n` here.
-/

namespace CliqueFactors.AllM

open Finset Relation CliqueFactors CliqueFactors.Three
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z H V : Finset α} {ι : α → ℕ} {c d : α → ℕ}
  {n k x0 i : ℕ}

/-- the least number of a high vertex in `V`, or `n + 2` -/
noncomputable def low (H : Finset α) (ι : α → ℕ) (n : ℕ) (V : Finset α) : ℕ :=
  (insert (n + 2) ((V.filter (· ∈ H)).image ι)).min' (insert_nonempty _ _)

/-- the weight of the high vertices in `V` -/
noncomputable def wt (H : Finset α) (ι : α → ℕ) (n : ℕ) (V : Finset α) : ℕ :=
  ∑ v ∈ V.filter (· ∈ H), 2 ^ (n + 1 - ι v)

theorem low_le {v : α} (hv : v ∈ V) (hH : v ∈ H) : low H ι n V ≤ ι v :=
  min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨v, mem_filter.2 ⟨hv, hH⟩, rfl⟩))

theorem low_le_top : low H ι n V ≤ n + 2 := min'_le _ _ (mem_insert_self _ _)

theorem low_mem (h : low H ι n V ≤ n + 1) : ∃ v ∈ V, v ∈ H ∧ ι v = low H ι n V := by
  have m : low H ι n V ∈ insert (n + 2) ((V.filter (· ∈ H)).image ι) := min'_mem _ _
  rcases mem_insert.1 m with e | m
  · omega
  · obtain ⟨v, hv, e⟩ := mem_image.1 m
    exact ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2, e⟩

theorem le_low {a : ℕ} (h : ∀ v ∈ V, v ∈ H → a ≤ ι v) (ha : a ≤ n + 2) : a ≤ low H ι n V := by
  refine le_min' _ _ _ fun j hj => ?_
  rcases mem_insert.1 hj with e | m
  · omega
  · obtain ⟨v, hv, e⟩ := mem_image.1 m
    exact e ▸ h v (mem_filter.1 hv).1 (mem_filter.1 hv).2

/-- **Theorem U1.** A counterexample with one accessible class in every state does not exist. -/
theorem a_one_impossible (hn : 4 ≤ n) (bd : Bounds F Y Z H ι n) (bktB : BKTq α (n - 1))
    (bktA : BKTq α n) (IH : Rooted F Z H ι n (k - 1)) (st : Rt F Y n k x0 c) (sub : Z ⊆ Y)
    (ne : Z.Nonempty) (nf : ¬ Finish F Y Z n k) :
    ∃ (c' : α → ℕ) (x : ℕ), Rt F Y n k x c' ∧ 2 ≤ (Ac F Y Z c' n).card := by
  by_contra hcon
  have hmax : ∀ (c' : α → ℕ) (x : ℕ), Rt F Y n k x c' → (Ac F Y Z c' n).card ≤ 1 := by
    intro c' x h
    by_contra h2
    exact hcon ⟨c', x, h, by omega⟩
  have exOne : ∃ (c : α → ℕ) (x i : ℕ), One F Y Z n k c x i := by
    obtain ⟨z, hz⟩ := ne
    have zY := sub hz
    have acc : c z ∈ Ac F Y Z c n :=
      mem_ac.2 ⟨st.lt z zY, .single ⟨st.lt z zY, Or.inl ⟨rfl, z, mem_cls.2 ⟨zY, rfl⟩, hz⟩⟩⟩
    have c1 : (Ac F Y Z c n).card = 1 := by
      have := hmax c x0 st
      have := card_pos.2 ⟨_, acc⟩
      omega
    obtain ⟨i, hi⟩ := card_eq_one.1 c1
    exact ⟨c, x0, i, st, sub, ⟨z, hz⟩, nf, hi, hmax⟩
  -- U1.1: the state with `low` least, then `wt` least
  have P1 : ∃ t, ∃ (c : α → ℕ) (x i : ℕ), One F Y Z n k c x i ∧ low H ι n (cls Y c i) = t := by
    obtain ⟨c, x, i, h⟩ := exOne
    exact ⟨_, c, x, i, h, rfl⟩
  set t := Nat.find P1 with ht
  have P2 : ∃ w, ∃ (c : α → ℕ) (x i : ℕ), One F Y Z n k c x i ∧ low H ι n (cls Y c i) = t ∧
      wt H ι n (cls Y c i) = w := by
    obtain ⟨c, x, i, h, e⟩ := Nat.find_spec P1
    exact ⟨_, c, x, i, h, e, rfl⟩
  have mint : ∀ (c' : α → ℕ) (x i' : ℕ), One F Y Z n k c' x i' → t ≤ low H ι n (cls Y c' i') :=
    fun c' x i' h => Nat.find_le ⟨c', x, i', h, rfl⟩
  obtain ⟨c, x0, i, h, lt, wte⟩ := Nat.find_spec P2
  have minw : ∀ (c' : α → ℕ) (x i' : ℕ), One F Y Z n k c' x i' → low H ι n (cls Y c' i') = t →
      wt H ι n (cls Y c i) ≤ wt H ι n (cls Y c' i') := fun c' x i' h' e =>
    wte.le.trans (Nat.find_le ⟨c', x, i', h', e, rfl⟩)
  clear_value t
  set V := cls Y c i with hV
  have hVY : V ⊆ Y := filter_subset _ _
  have cV : V.card = k := h.card_V
  have kpos : 1 ≤ k := h.k_pos
  have ZV : Z ⊆ V := h.Z_sub
  have cB : (Y \ V).card = (n - 1) * k + 1 := h.card_B
  have t2 : 2 ≤ t := lt ▸ le_low (fun v _ hv => (mem_Icc.1 (bd.idx v hv)).1) (by omega)
  have ttop : t ≤ n + 2 := lt ▸ low_le_top
  have cBe : ∀ y ∈ Y \ V, ((Y \ V).erase y).card = k * (n - 1) := fun y hy => by
    rw [card_erase_of_mem hy, cB, Nat.mul_comm]; omega
  have splitB : ∀ v, deg F (Y \ V) v + deg F V v = deg F Y v := fun v => deg_split hVY v
  have BZ : ∀ w ∈ Y \ V, w ∉ Z := fun w hw hz => (mem_sdiff.1 hw).2 (ZV hz)
  -- goodness, from a missing number
  have good : ∀ (W : Finset α) (s : ℕ), W ⊆ Y \ V → W.card = k * (n - 1) → s ∈ Icc 2 (n + 1) →
      (∀ w ∈ W, w ∈ H → ι w = s → s = n + 1 ∧ 2 ≤ deg F V w) →
      (∀ w ∈ W, w ∈ H → ι w < s → 2 ≤ deg F V w) → ∃ d, Equit F W (n - 1) k d := by
    intro W s WB cW hs hat hlt
    have s' := mem_Icc.1 hs
    have facts : ∀ w ∈ W, deg F W w + deg F V w ≤ deg F Y w ∧ 1 ≤ deg F V w ∧ w ∈ Y ∧
        (if w ∈ Z then 0 else 1) = 1 := by
      intro w hw
      have wB := WB hw
      refine ⟨?_, h.hits wB, (mem_sdiff.1 wB).1, if_neg (BZ w wB)⟩
      have := deg_mono (F := F) WB w
      have := splitB w
      omega
    have idx : ∀ U : Finset α, U ⊆ H → (U.image ι).card = U.card := fun U hU =>
      card_image_of_injOn (bd.inj.mono fun v hv => hU hv)
    refine bktB F W k cW ⟨fun l l1 ln => ?_, ?_⟩
    · set U := W.filter fun v => 2 * (n - 1) - l ≤ deg F W v with hU
      have each : ∀ v ∈ U, v ∈ H ∧ 2 ≤ ι v ∧ ι v ≠ s ∧ ι v ≤ l + 1 ∧ (ι v = l + 1 → s ≤ l) := by
        intro v hv
        obtain ⟨vW, big⟩ := mem_filter.1 hv
        obtain ⟨f1, f2, vY, f3⟩ := facts v vW
        have vH : v ∈ H := by
          by_contra vH
          have := bd.normal v vY vH
          omega
        have i2 := mem_Icc.1 (bd.idx v vH)
        have a := bd.high v vY vH
        have vn : ι v ≤ n := by
          by_contra hc
          have := a.2 (by omega)
          omega
        have b := a.1 vn
        have s1 : ι v + deg F V v ≤ l + 2 := by omega
        have ns : ι v ≠ s := fun e => by
          have := (hat v vW vH e).1
          omega
        refine ⟨vH, i2.1, ns, by omega, fun e => ?_⟩
        by_contra hc
        have := hlt v vW vH (by omega)
        omega
      have UH : U ⊆ H := fun v hv => (each v hv).1
      rw [← idx U UH]
      by_cases sl : s ≤ l
      · have : U.image ι ⊆ (Icc 2 (l + 1)).erase s := fun j hj => by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
          obtain ⟨-, a, ns, b, -⟩ := each v hv
          exact mem_erase.2 ⟨ns, mem_Icc.2 ⟨a, b⟩⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_Icc.2 ⟨s'.1, by omega⟩), Nat.card_Icc] at this
        omega
      · have : U.image ι ⊆ Icc 2 l := fun j hj => by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
          obtain ⟨-, a, -, b, e⟩ := each v hv
          refine mem_Icc.2 ⟨a, ?_⟩
          by_contra hc
          exact sl (e (by omega))
        have := card_le_card this
        rw [Nat.card_Icc] at this
        omega
    · set U := W.filter fun v => n - 1 ≤ deg F W v with hU
      have each : ∀ v ∈ U, v ∈ H ∧ ι v ∈ (Icc 2 (n + 1)).erase s := by
        intro v hv
        obtain ⟨vW, big⟩ := mem_filter.1 hv
        obtain ⟨f1, f2, vY, f3⟩ := facts v vW
        have vH : v ∈ H := by
          by_contra vH
          have := bd.normal v vY vH
          omega
        refine ⟨vH, mem_erase.2 ⟨fun e => ?_, bd.idx v vH⟩⟩
        obtain ⟨sn, two⟩ := hat v vW vH e
        have := (bd.high v vY vH).2 (e.trans sn)
        omega
      have UH : U ⊆ H := fun v hv => (each v hv).1
      rw [← idx U UH]
      have : U.image ι ⊆ (Icc 2 (n + 1)).erase s := fun j hj => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
        exact (each v hv).2
      have := card_le_card this
      rw [card_erase_of_mem hs, Nat.card_Icc] at this
      omega
  -- the high vertex of least number in `V`
  have inj_ne : ∀ u v : α, u ∈ H → v ∈ H → u ∈ V → v ∉ V → ι v ≠ ι u := by
    intro u v uH vH uV vV e
    exact vV (bd.inj vH uH e ▸ uV)
  -- U1.2
  have two : ∀ w ∈ Y \ V, w ∈ H → ι w < t → 2 ≤ deg F V w := by
    by_contra hc
    push Not at hc
    obtain ⟨w0, hw0, w0H, w0t, w0d⟩ := hc
    set bad := (Y \ V).filter fun w => w ∈ H ∧ ι w < t ∧ deg F V w < 2 with hbad
    obtain ⟨w, hw, wmin⟩ := exists_min_image bad ι ⟨w0, mem_filter.2 ⟨hw0, w0H, w0t, w0d⟩⟩
    obtain ⟨wB, wH, wt', wd⟩ := mem_filter.1 hw
    have w1 : deg F V w = 1 := by
      have : 1 ≤ deg F V w := h.hits wB
      omega
    obtain ⟨z, hz⟩ := card_eq_one.1 w1
    have zm : z ∈ V.filter (F.Adj w) := hz ▸ mem_singleton_self z
    obtain ⟨zV, wz⟩ := mem_filter.1 zm
    obtain ⟨d, hd⟩ := good ((Y \ V).erase w) (ι w) (erase_subset _ _) (cBe w wB) (bd.idx w wH)
      (fun u hu uH e => by
        exact absurd (bd.inj uH wH e) (mem_erase.1 hu).1)
      (fun u hu uH lt' => by
        by_contra hc
        have : u ∈ bad := mem_filter.2 ⟨mem_of_mem_erase hu, uH, by omega, by omega⟩
        exact absurd (wmin u this) (not_le.2 lt'))
    by_cases zZ : z ∈ Z
    · exact h.not_solo_Z wB zV zZ wz w1 hd
    obtain ⟨c', x, h', e⟩ := h.swap bd wB zV zZ wz w1 hd (Or.inl ⟨ι w, bd.idx w wH, by
      intro v hv vH
      rcases mem_insert.1 hv with e | m
      · have := low_le (ι := ι) (n := n) zV (e ▸ vH)
        rw [lt] at this
        rw [e]; omega
      · exact fun e => (mem_erase.1 m).1 (bd.inj vH wH e)⟩)
    have a := mint c' x i h'
    have b : low H ι n (cls Y c' i) ≤ ι w :=
      low_le (by rw [e]; exact mem_insert_self _ _) wH
    omega
  have goody : ∀ y ∈ Y \ V, ∃ d, Equit F ((Y \ V).erase y) (n - 1) k d := by
    intro y hy
    refine good _ (min t (n + 1)) (erase_subset _ _) (cBe y hy) (mem_Icc.2 ⟨by omega, by omega⟩)
      (fun w hw wH e => ?_) fun w hw wH lt' => two w (mem_of_mem_erase hw) wH (by omega)
    have wB := mem_of_mem_erase hw
    by_cases tt : t ≤ n + 1
    · obtain ⟨u, uV, uH, ue⟩ := low_mem (lt ▸ tt : low H ι n V ≤ n + 1)
      exact absurd (e.trans (by omega)) (inj_ne u w uH wH uV (mem_sdiff.1 wB).2)
    · exact ⟨by omega, two w wB wH (by omega)⟩
  set S : α → Finset α := fun z => (Y \ V).filter fun y => F.Adj y z ∧ deg F V y = 1 with hS
  have memS : ∀ z y, y ∈ S z ↔ y ∈ Y \ V ∧ F.Adj y z ∧ deg F V y = 1 := fun z y => mem_filter
  have SZ : ∀ z ∈ Z, S z = ∅ := by
    intro z hz
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨yB, a, d1⟩ := (memS z y).1 hy
    obtain ⟨d, hd⟩ := goody y yB
    exact h.not_solo_Z yB (ZV hz) hz a d1 hd
  -- two solo vertices at `z` that miss each other
  have clq : ∀ z ∈ V, z ∉ Z → ∀ y1 ∈ S z, ∀ y2 ∈ S z, y1 ≠ y2 →
      ((∃ j ∈ Icc 2 (n + 1), ∀ v ∈ insert z ((Y \ V).erase y1), v ∈ H → ι v ≠ j) ∨
        deg F ((Y \ V).erase y1) z + 1 ≤ n - 1) → F.Adj y1 y2 := by
    intro z zV zZ y1 h1 y2 h2 ne12 room
    obtain ⟨y1B, a1, d1⟩ := (memS z y1).1 h1
    obtain ⟨y2B, a2, d2⟩ := (memS z y2).1 h2
    by_contra na
    obtain ⟨d, hd⟩ := goody y1 y1B
    obtain ⟨c', x, h', e⟩ := h.swap bd y1B zV zZ a1 d1 hd room
    exact h.no_second h' e y2B zV a2 d2 ne12.symm na
  have normal_room : ∀ z ∈ V, z ∉ H → z ∉ Z → ∀ y1 ∈ S z,
      deg F ((Y \ V).erase y1) z + 1 ≤ n - 1 := by
    intro z zV zH zZ y1 h1
    obtain ⟨y1B, a1, -⟩ := (memS z y1).1 h1
    have a := bd.normal z (hVY zV) zH
    rw [if_neg zZ] at a
    have b := splitB z
    have : deg F ((Y \ V).erase y1) z + 1 = deg F (Y \ V) z := by
      unfold deg
      rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨y1B, a1.symm⟩)]
    omega
  -- a clique in `Y \ V` has at most `n - 1` vertices
  have cl_le : ∀ T : Finset α, T ⊆ Y \ V → (∀ a ∈ T, ∀ b ∈ T, a ≠ b → F.Adj a b) →
      T.card ≤ n - 1 := by
    intro T TB cl
    have : T.card ≤ ((range n).erase i).card := by
      refine card_le_card_of_injOn c (fun v hv => ?_) fun a ha b hb e => ?_
      · obtain ⟨vY, vV⟩ := mem_sdiff.1 (TB hv)
        exact mem_erase.2 ⟨fun e => vV (mem_cls.2 ⟨vY, e⟩), mem_range.2 (h.st.lt v vY)⟩
      · by_contra ne'
        exact h.st.prop a (mem_sdiff.1 (TB ha)).1 b (mem_sdiff.1 (TB hb)).1 (cl a ha b hb ne') e
    rwa [card_erase_of_mem (mem_range.2 h.lt), card_range] at this
  -- U1.4
  have small_S : ∀ z ∈ V, z ∉ Z → (z ∉ H ∨ ∃ u ∈ V, u ∈ H ∧ u ≠ z) → (S z).card ≤ n - 2 := by
    intro z zV zZ kind
    have room : ∀ y1 ∈ S z, (∃ j ∈ Icc 2 (n + 1), ∀ v ∈ insert z ((Y \ V).erase y1),
        v ∈ H → ι v ≠ j) ∨ deg F ((Y \ V).erase y1) z + 1 ≤ n - 1 := by
      intro y1 h1
      rcases kind with zH | ⟨u, uV, uH, uz⟩
      · exact Or.inr (normal_room z zV zH zZ y1 h1)
      refine Or.inl ⟨ι u, bd.idx u uH, fun v hv vH e => ?_⟩
      have vu : v = u := bd.inj vH uH e
      rcases mem_insert.1 hv with e' | m
      · exact uz (vu.symm.trans e')
      · exact (mem_sdiff.1 (mem_of_mem_erase m)).2 (vu ▸ uV)
    have SB : S z ⊆ Y \ V := filter_subset _ _
    have cl : ∀ a ∈ S z, ∀ b ∈ S z, a ≠ b → F.Adj a b := fun a ha b hb ne' =>
      clq z zV zZ a ha b hb ne' (room a ha)
    have le := cl_le _ SB cl
    by_contra big
    have full : (S z).card = n - 1 := by omega
    set K := insert z (S z) with hK
    have zS : z ∉ S z := fun m => (mem_sdiff.1 (SB m)).2 zV
    have cK : K.card = n := by rw [hK, card_insert_of_notMem zS, full]; omega
    have KY : K ⊆ Y := insert_subset (hVY zV) (SB.trans sdiff_subset)
    have KZ : ∀ v ∈ K, v ∉ Z := by
      intro v hv
      rcases mem_insert.1 hv with e | m
      · exact e ▸ zZ
      · exact BZ v (SB m)
    have Kcl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → F.Adj a b := by
      intro a ha b hb ne'
      rcases mem_insert.1 ha with ea | ma <;> rcases mem_insert.1 hb with eb | mb
      · exact absurd (ea.trans eb.symm) ne'
      · exact ea ▸ ((memS z b).1 mb).2.1.symm
      · exact eb ▸ ((memS z a).1 ma).2.1
      · exact cl a ma b mb ne'
    have inj : Set.InjOn c K := fun a ha b hb e => by
      by_contra ne'
      exact h.st.prop a (KY ha) b (KY hb) (Kcl a ha b hb ne') e
    have img : K.image c = range n := by
      refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hj
        exact mem_range.2 (h.st.lt v (KY hv))
      · rw [card_image_of_injOn inj, cK, card_range]
    have one : ∀ j < n, (K.filter fun v => c v = j).card = 1 := by
      intro j hj
      obtain ⟨v, hv, e⟩ := mem_image.1 (img.symm ▸ mem_range.2 hj : j ∈ K.image c)
      refine card_eq_one.2 ⟨v, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hv, e⟩, fun u hu => ?_⟩⟩
      obtain ⟨uK, ue⟩ := mem_filter.1 hu
      exact inj uK hv (ue.trans e.symm)
    refine h.nf (h.st.lemmaK_hall kpos KY KZ one (fun T TK Tne => ?_) fun st' =>
      IH (Y \ K) c x0 (fun v hv => mem_sdiff.2 ⟨sub hv, fun m => KZ v m hv⟩)
        (bd.mono sdiff_subset) st')
    have inner : ∀ v ∈ K, deg F (Y \ K) v + (n - 1) = deg F Y v := by
      intro v hv
      have : deg F K v = n - 1 := by
        have e : K.filter (F.Adj v) = K.erase v := by
          ext u
          rw [mem_filter, mem_erase]
          exact ⟨fun ⟨m, a⟩ => ⟨a.ne', m⟩, fun ⟨ne', m⟩ => ⟨m, Kcl v hv u m ne'.symm⟩⟩
        unfold deg
        rw [e, card_erase_of_mem hv, cK]
      rw [← this]
      exact deg_split KY v
    have Tn : T.card ≤ n := cK ▸ card_le_card TK
    by_cases nor : ∃ v ∈ T, v ∉ H
    · obtain ⟨v, vT, vH⟩ := nor
      refine ⟨v, vT, ?_⟩
      have a := bd.normal v (KY (TK vT)) vH
      rw [if_neg (KZ v (TK vT))] at a
      have := inner v (TK vT)
      omega
    push Not at nor
    obtain ⟨v, vT, vmax⟩ := exists_max_image T ι Tne
    refine ⟨v, vT, ?_⟩
    have vH := nor v vT
    have idx : (T.image ι).card = T.card :=
      card_image_of_injOn (bd.inj.mono fun u hu => nor u hu)
    have T1 : T.card ≤ ι v - 1 := by
      have : T.image ι ⊆ Icc 2 (ι v) := fun j hj => by
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hj
        exact mem_Icc.2 ⟨(mem_Icc.1 (bd.idx u (nor u hu))).1, vmax u hu⟩
      have := card_le_card this
      rw [idx, Nat.card_Icc] at this
      omega
    have a := bd.high v (KY (TK vT)) vH
    have nz : (if v ∈ Z then 0 else 1) = 1 := if_neg (KZ v (TK vT))
    have vi := mem_Icc.1 (bd.idx v vH)
    have := inner v (TK vT)
    by_cases vn : ι v ≤ n
    · have := a.1 vn; omega
    have := a.2 (by omega)
    have T2 : T.card ≤ n - 1 := by
      rcases kind with zH | ⟨u, uV, uH, uz⟩
      · have : T ⊆ K.erase z := fun w hw =>
          mem_erase.2 ⟨fun e => zH (e ▸ nor w hw), TK hw⟩
        have := card_le_card this
        rwa [card_erase_of_mem (mem_insert_self _ _), cK] at this
      · have : T.image ι ⊆ (Icc 2 (n + 1)).erase (ι u) := fun j hj => by
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hj
          refine mem_erase.2 ⟨fun e => ?_, bd.idx w (nor w hw)⟩
          have wu : w = u := bd.inj (nor w hw) uH e
          rcases mem_insert.1 (TK hw) with e' | m
          · exact uz (wu.symm.trans e')
          · exact (mem_sdiff.1 (SB m)).2 (wu ▸ uV)
        have := card_le_card this
        rw [idx, card_erase_of_mem (bd.idx u uH), Nat.card_Icc] at this
        omega
    omega
  -- U1.3
  have only : ∀ z ∈ V, z ∈ H → t < ι z → z ∉ Z → ∀ y ∈ S z, y ∈ H ∧ t < ι y ∧ ι y < ι z := by
    intro z zV zH tz zZ y hy
    obtain ⟨yB, a, d1⟩ := (memS z y).1 hy
    have zi := mem_Icc.1 (bd.idx z zH)
    obtain ⟨u, uV, uH, ue⟩ := low_mem (lt ▸ (by omega : t ≤ n + 1) : low H ι n V ≤ n + 1)
    rw [lt] at ue
    have uz : u ≠ z := fun e => by rw [e] at ue; omega
    by_contra hc
    have after : y ∈ H → ι z < ι y := fun yH => by
      have yz : ι y ≠ ι z := inj_ne z y zH yH zV (mem_sdiff.1 yB).2
      by_contra hc'
      have t_lt : t < ι y := by
        have ne' : ι y ≠ t := ue ▸ inj_ne u y uH yH uV (mem_sdiff.1 yB).2
        by_contra hc''
        have := two y yB yH (by omega)
        omega
      exact hc ⟨yH, t_lt, by omega⟩
    obtain ⟨d, hd⟩ := goody y yB
    obtain ⟨c', x, h', e⟩ := h.swap bd yB zV zZ a d1 hd (Or.inl ⟨t, mem_Icc.2 ⟨t2, by omega⟩, by
      intro v hv vH e
      have vu : v = u := bd.inj vH uH (e.trans ue.symm)
      rcases mem_insert.1 hv with e' | m
      · exact uz (vu.symm.trans e')
      · exact (mem_sdiff.1 (mem_of_mem_erase m)).2 (vu ▸ uV)⟩)
    have low' : low H ι n (cls Y c' i) = t := by
      rw [e]
      refine le_antisymm (ue ▸ low_le (mem_insert_of_mem (mem_erase.2 ⟨uz, uV⟩)) uH)
        (le_low (fun v hv vH => ?_) ttop)
      rcases mem_insert.1 hv with e' | m
      · have := after (e' ▸ vH)
        rw [e']; omega
      · exact lt.symm.le.trans (low_le (mem_of_mem_erase m) vH)
    have le : ∑ v ∈ V.filter (· ∈ H), 2 ^ (n + 1 - ι v) ≤ wt H ι n (cls Y c' i) :=
      minw c' x i h' low'
    have zf : z ∈ V.filter (· ∈ H) := mem_filter.2 ⟨zV, zH⟩
    have yf : y ∉ (V.filter (· ∈ H)).erase z := fun m =>
      (mem_sdiff.1 yB).2 (mem_filter.1 (mem_of_mem_erase m)).1
    have old : 2 ^ (n + 1 - ι z) + ∑ v ∈ (V.filter (· ∈ H)).erase z, 2 ^ (n + 1 - ι v) =
        ∑ v ∈ V.filter (· ∈ H), 2 ^ (n + 1 - ι v) :=
      add_sum_erase _ (fun v => 2 ^ (n + 1 - ι v)) zf
    have pos : 0 < 2 ^ (n + 1 - ι z) := Nat.two_pow_pos _
    have : wt H ι n (cls Y c' i) < ∑ v ∈ V.filter (· ∈ H), 2 ^ (n + 1 - ι v) := by
      rw [e]
      try rw [← hV]
      unfold wt
      rw [filter_insert]
      split_ifs with yH
      · rw [filter_erase, sum_insert yf]
        have yi := mem_Icc.1 (bd.idx y yH)
        have := after yH
        have : 2 ^ (n + 1 - ι y) < 2 ^ (n + 1 - ι z) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · rw [filter_erase]
        omega
    omega
  have few : ∀ z ∈ V, z ∈ H → t < ι z → z ∉ Z → (S z).card ≤ ι z - t - 1 := by
    intro z zV zH tz zZ
    have idx : ((S z).image ι).card = (S z).card :=
      card_image_of_injOn (bd.inj.mono fun y hy => (only z zV zH tz zZ y hy).1)
    have : (S z).image ι ⊆ Ioo t (ι z) := fun j hj => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
      exact mem_Ioo.2 (only z zV zH tz zZ y hy).2
    have := card_le_card this
    rwa [idx, Nat.card_Ioo] at this
  -- F1 and F2
  have cY : Y.card = k * n + 1 := by
    have a := card_sdiff_add_card_eq_card hVY
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [cB, cV, Nat.add_sub_cancel] at a
    rw [← a]; ring
  have F1 : 2 ≤ Z.card := by
    by_contra hc
    have : Z.card = 1 := by
      have := card_pos.2 h.ne
      omega
    obtain ⟨z0, e⟩ := card_eq_one.1 this
    have z0Z : z0 ∈ Z := e ▸ mem_singleton_self z0
    have nZ : ∀ v ∈ Y.erase z0, v ∉ Z := fun v hv m => by
      rw [e, mem_singleton] at m
      exact (mem_erase.1 hv).1 m
    exact h.nf (finish_delete bd bktA cY sub z0Z (fun v hv _ => nZ v hv)
      (fun v hv m => absurd m (nZ v hv)))
  have F2 : ∃ z ∈ Z, z ∉ H ∨ n ≤ ι z := by
    by_contra hc
    push Not at hc
    obtain ⟨z0, z0Z, zmin⟩ := exists_min_image Z ι h.ne
    refine h.nf (finish_delete bd bktA cY sub z0Z (fun v _ vH m => vH (hc v m).1)
      fun v hv vZ vH => ⟨(hc z0 z0Z).1, lt_of_le_of_ne (zmin v vZ) fun e => ?_, (hc v vZ).2.le⟩)
    exact (mem_erase.1 hv).1 (bd.inj (hc z0 z0Z).1 vH e).symm
  -- U1.5
  have total : 2 * ((n - 1) * k + 1) ≤ ∑ z ∈ V, (deg F (Y \ V) z + (S z).card) := by
    have a : ∑ z ∈ V, deg F (Y \ V) z = ∑ y ∈ Y \ V, deg F V y := by
      unfold deg
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => if_congr (F.adj_comm _ _) rfl rfl
    have b : ∑ z ∈ V, (S z).card = ∑ y ∈ Y \ V, if deg F V y = 1 then 1 else 0 := by
      simp only [hS, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases e : deg F V y = 1
      · simp only [e, and_true, if_true]
        rw [← card_filter]
        exact e
      · simp [e]
    rw [sum_add_distrib, a, b, ← sum_add_distrib, ← cB, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    have : 1 ≤ deg F V y := h.hits hy
    split_ifs <;> omega
  set ex : α → ℤ := fun z => (deg F (Y \ V) z : ℤ) + ((S z).card : ℤ) - (2 * (n : ℤ) - 3) with hex
  have tot : (k : ℤ) + 2 ≤ ∑ z ∈ V, ex z := by
    have a : ((2 * ((n - 1) * k + 1) : ℕ) : ℤ) ≤
        ∑ z ∈ V, ((deg F (Y \ V) z : ℤ) + ((S z).card : ℤ)) := by
      exact_mod_cast total
    have e : ∑ z ∈ V, ex z =
        ∑ z ∈ V, ((deg F (Y \ V) z : ℤ) + ((S z).card : ℤ)) - (k : ℤ) * (2 * (n : ℤ) - 3) := by
      rw [hex, sum_sub_distrib, sum_const, cV, nsmul_eq_mul]
    have n1 : 1 ≤ n := by omega
    push_cast [Nat.cast_sub n1] at a
    rw [e]
    linear_combination a
  have degB : ∀ z ∈ V, deg F (Y \ V) z = deg F Y z := by
    intro z zV
    have : deg F V z = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun u hu a =>
      h.indep z zV u hu a)
    have := splitB z
    omega
  -- the excess of each kind of vertex
  have e_nor : ∀ z ∈ V, z ∉ H → z ∉ Z → ex z ≤ 0 := by
    intro z zV zH zZ
    have a := bd.normal z (hVY zV) zH
    rw [if_neg zZ] at a
    have := small_S z zV zZ (Or.inl zH)
    have := degB z zV
    simp only [hex]; omega
  have e_norZ : ∀ z ∈ V, z ∉ H → z ∈ Z → ex z ≤ 3 - n := by
    intro z zV zH zZ
    have a := bd.normal z (hVY zV) zH
    rw [if_pos zZ] at a
    have : (S z).card = 0 := by rw [SZ z zZ, card_empty]
    have := degB z zV
    simp only [hex]; omega
  have e_gt : ∀ z ∈ V, z ∈ H → t < ι z → z ∉ Z →
      (ι z ≤ n → ex z ≤ 2 - (t : ℤ)) ∧ (ι z = n + 1 → ex z ≤ 3 - (t : ℤ)) := by
    intro z zV zH tz zZ
    have a := bd.high z (hVY zV) zH
    have nz : (if z ∈ Z then 0 else 1) = 1 := if_neg zZ
    have := few z zV zH tz zZ
    have := degB z zV
    refine ⟨fun zn => ?_, fun zn => ?_⟩
    · have := a.1 zn
      simp only [hex]; omega
    · have := a.2 zn
      simp only [hex]; omega
  have e_Z : ∀ z ∈ V, z ∈ H → z ∈ Z →
      (ι z ≤ n → ex z ≤ 4 - (ι z : ℤ)) ∧ (ι z = n + 1 → ex z ≤ 4 - (n : ℤ)) := by
    intro z zV zH zZ
    have a := bd.high z (hVY zV) zH
    have nz : (if z ∈ Z then 0 else 1) = 0 := if_pos zZ
    have : (S z).card = 0 := by rw [SZ z zZ, card_empty]
    have := degB z zV
    refine ⟨fun zn => ?_, fun zn => ?_⟩
    · have := a.1 zn
      simp only [hex]; omega
    · have := a.2 zn
      simp only [hex]; omega
  -- the cases
  by_cases Je : ∀ z ∈ V, z ∉ H
  · have : ∑ z ∈ V, ex z ≤ 0 := sum_nonpos fun z zV => by
      by_cases zZ : z ∈ Z
      · have := e_norZ z zV (Je z zV) zZ
        omega
      · exact e_nor z zV (Je z zV) zZ
    omega
  push Not at Je
  obtain ⟨z1, z1V, z1H⟩ := Je
  have tn1 : t ≤ n + 1 := by
    have := low_le (ι := ι) (n := n) z1V z1H
    have := (mem_Icc.1 (bd.idx z1 z1H)).2
    omega
  obtain ⟨u, uV, uH, ue⟩ := low_mem (lt ▸ tn1 : low H ι n V ≤ n + 1)
  rw [lt] at ue
  have split_u : ex u + ∑ z ∈ V.erase u, ex z = ∑ z ∈ V, ex z := add_sum_erase _ ex uV
  have cVu : (V.erase u).card + 1 = k := by rw [card_erase_add_one uV, cV]
  have other : ∀ z ∈ V.erase u, z ∈ H → t < ι z := by
    intro z hz zH
    obtain ⟨zu, zV⟩ := mem_erase.1 hz
    have a := low_le (ι := ι) (n := n) zV zH
    rw [lt] at a
    refine lt_of_le_of_ne a fun e => zu (bd.inj zH uH (by omega))
  by_cases J2 : ∃ z ∈ V.erase u, z ∈ H
  · obtain ⟨x, xu, xH⟩ := J2
    have tn : t ≤ n := by
      have := other x xu xH
      have := (mem_Icc.1 (bd.idx x xH)).2
      omega
    set P : α → Prop := fun z => z ∈ H ∧ ((ι z = 3 ∧ z ∈ Z) ∨ (ι z = n + 1 ∧ z ∉ Z)) with hP
    have each : ∀ z ∈ V.erase u, ex z ≤ if P z then 1 else 0 := by
      intro z hz
      have zV := mem_of_mem_erase hz
      by_cases zH : z ∈ H
      swap
      · rw [if_neg (fun p : P z => zH p.1)]
        by_cases zZ : z ∈ Z
        · have := e_norZ z zV zH zZ
          omega
        · exact e_nor z zV zH zZ
      have tz := other z hz zH
      have zi := mem_Icc.1 (bd.idx z zH)
      by_cases zZ : z ∈ Z
      · have a := e_Z z zV zH zZ
        by_cases p : P z
        · rw [if_pos p]
          by_cases zn : ι z ≤ n
          · have := a.1 zn; omega
          · have := a.2 (by omega); omega
        · rw [if_neg p]
          have : ι z ≠ 3 := fun e => p ⟨zH, Or.inl ⟨e, zZ⟩⟩
          by_cases zn : ι z ≤ n
          · have := a.1 zn; omega
          · have := a.2 (by omega); omega
      · have a := e_gt z zV zH tz zZ
        by_cases p : P z
        · rw [if_pos p]
          by_cases zn : ι z ≤ n
          · have := a.1 zn; omega
          · have := a.2 (by omega); omega
        · rw [if_neg p]
          have : ι z ≠ n + 1 := fun e => p ⟨zH, Or.inr ⟨e, zZ⟩⟩
          have := a.1 (by omega)
          omega
    have count : ∀ T : Finset α, ∑ z ∈ T, (if P z then (1 : ℤ) else 0) ≤ T.card := by
      intro T
      have := sum_le_sum (s := T) (f := fun z => if P z then (1 : ℤ) else 0) (g := fun _ => 1)
        fun z _ => by split_ifs <;> omega
      simpa using this
    by_cases uZ : u ∈ Z
    · have a := (e_Z u uV uH uZ).1 (by omega)
      have b := (sum_le_sum each).trans (count _)
      omega
    have a : ex u ≤ (n : ℤ) + 1 - t := by
      have b := (bd.high u (hVY uV) uH).1 (by omega)
      have nz : (if u ∈ Z then 0 else 1) = 1 := if_neg uZ
      have := small_S u uV uZ (Or.inr ⟨x, mem_of_mem_erase xu, xH, (mem_erase.1 xu).1⟩)
      have := degB u uV
      simp only [hex]; omega
    obtain ⟨z0, z0Z, kind⟩ := F2
    have z0u : z0 ∈ V.erase u := mem_erase.2 ⟨fun e => uZ (e ▸ z0Z), ZV z0Z⟩
    have z0V := ZV z0Z
    have z0ex : ex z0 ≤ 4 - (n : ℤ) := by
      by_cases zH : z0 ∈ H
      · have zn := kind.resolve_left (fun m => m zH)
        have zi := mem_Icc.1 (bd.idx z0 zH)
        have a := e_Z z0 z0V zH z0Z
        by_cases zn' : ι z0 ≤ n
        · have := a.1 zn'; omega
        · exact a.2 (by omega)
      · have := e_norZ z0 z0V zH z0Z
        omega
    have nP : ¬ P z0 := by
      rintro ⟨zH, ⟨e, -⟩ | ⟨-, m⟩⟩
      · have := kind.resolve_left (fun m => m zH)
        omega
      · exact m z0Z
    have s0 : ex z0 + ∑ z ∈ (V.erase u).erase z0, ex z = ∑ z ∈ V.erase u, ex z :=
      add_sum_erase _ ex z0u
    have b := (sum_le_sum (s := (V.erase u).erase z0) fun z hz =>
      each z (mem_of_mem_erase hz)).trans (count _)
    have := card_erase_add_one z0u
    omega
  push Not at J2
  by_cases uZ : u ∈ Z
  · have a : ex u ≤ 2 := by
      have b := e_Z u uV uH uZ
      by_cases un : ι u ≤ n
      · have := b.1 un; omega
      · have := b.2 (by have := (mem_Icc.1 (bd.idx u uH)).2; omega)
        omega
    have b : ∑ z ∈ V.erase u, ex z ≤ 0 := sum_nonpos fun z hz => by
      have zV := mem_of_mem_erase hz
      by_cases zZ : z ∈ Z
      · have := e_norZ z zV (J2 z hz) zZ
        omega
      · exact e_nor z zV (J2 z hz) zZ
    omega
  have Zsub : Z ⊆ V.erase u := fun z hz => mem_erase.2 ⟨fun e => uZ (e ▸ hz), ZV hz⟩
  have rest : ∑ z ∈ V.erase u, ex z ≤ (Z.card : ℤ) * (3 - n) := by
    have a : ∑ z ∈ V.erase u, ex z ≤ ∑ z ∈ V.erase u, if z ∈ Z then (3 - (n : ℤ)) else 0 := by
      refine sum_le_sum fun z hz => ?_
      have zV := mem_of_mem_erase hz
      split_ifs with zZ
      · exact e_norZ z zV (J2 z hz) zZ
      · exact e_nor z zV (J2 z hz) zZ
    rwa [sum_ite_mem, inter_eq_right.2 Zsub, sum_const, nsmul_eq_mul] at a
  have qk : Z.card + 1 ≤ k := by
    have := card_le_card Zsub
    omega
  have neg : (Z.card : ℤ) * (3 - n) ≤ -(Z.card : ℤ) := by
    have := mul_le_mul_of_nonneg_left (show (3 : ℤ) - n ≤ -1 by omega) (Int.natCast_nonneg Z.card)
    simpa using this
  have nz : (if u ∈ Z then 0 else 1) = 1 := if_neg uZ
  have dB := degB u uV
  have SN : (S u).card ≤ deg F (Y \ V) u := card_le_card fun y hy => by
    obtain ⟨yB, a, -⟩ := (memS u y).1 hy
    exact mem_filter.2 ⟨yB, a.symm⟩
  have ui := mem_Icc.1 (bd.idx u uH)
  by_cases un : ι u ≤ n
  swap
  · have := (bd.high u (hVY uV) uH).2 (by omega)
    have a : ex u ≤ 3 := by simp only [hex]; omega
    omega
  have dY := (bd.high u (hVY uV) uH).1 un
  have key : (Z.card : ℤ) * ((n : ℤ) - 2) ≤
      (deg F (Y \ V) u : ℤ) + ((S u).card : ℤ) - 2 * n := by
    have a : ex u = (deg F (Y \ V) u : ℤ) + ((S u).card : ℤ) - (2 * (n : ℤ) - 3) := rfl
    have b : (Z.card : ℤ) * ((n : ℤ) - 2) = -((Z.card : ℤ) * (3 - n)) + Z.card := by ring
    omega
  have q2 : Z.card = 2 := by
    by_contra hc
    have q3 : (3 : ℤ) ≤ Z.card := by omega
    have := mul_le_mul_of_nonneg_right q3 (show (0 : ℤ) ≤ (n : ℤ) - 2 by omega)
    omega
  rw [q2] at key
  push_cast at key
  have t_eq : t = 2 := by omega
  have Nu : deg F (Y \ V) u = 2 * n - 2 := by omega
  have Su : (S u).card = 2 * n - 2 := by omega
  have Sall : ∀ y ∈ Y \ V, F.Adj u y → y ∈ S u := by
    have e : S u = (Y \ V).filter (F.Adj u) := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by unfold deg at Nu; omega)
      obtain ⟨yB, a, -⟩ := (memS u y).1 hy
      exact mem_filter.2 ⟨yB, a.symm⟩
    exact fun y yB a => e ▸ mem_filter.2 ⟨yB, a⟩
  have SB : S u ⊆ Y \ V := filter_subset _ _
  have noH : ∀ y ∈ S u, y ∉ H := by
    intro y hy yH
    obtain ⟨yB, -, d1⟩ := (memS u y).1 hy
    have yu : ι y ≠ t := ue ▸ inj_ne u y uH yH uV (mem_sdiff.1 yB).2
    have y2 := (mem_Icc.1 (bd.idx y yH)).1
    have adj_all : (S u).erase y ⊆ (Y \ V).filter (F.Adj y) := by
      intro y' hy'
      obtain ⟨ne', m⟩ := mem_erase.1 hy'
      refine mem_filter.2 ⟨SB m, clq u uV uZ y hy y' m ne'.symm
        (Or.inl ⟨ι y, bd.idx y yH, fun v hv vH e => ?_⟩)⟩
      have vy : v = y := bd.inj vH yH e
      rcases mem_insert.1 hv with e' | w
      · exact (mem_sdiff.1 yB).2 (vy.symm.trans e' ▸ uV)
      · exact (mem_erase.1 w).1 vy
    have big := card_le_card adj_all
    rw [card_erase_of_mem hy, Su] at big
    change _ ≤ deg F (Y \ V) y at big
    have := splitB y
    have a := bd.high y (mem_sdiff.1 yB).1 yH
    have yz : (if y ∈ Z then 0 else 1) = 1 := if_neg (BZ y yB)
    have yi := (mem_Icc.1 (bd.idx y yH)).2
    by_cases yn : ι y ≤ n
    · have := a.1 yn; omega
    · have := a.2 (by omega); omega
  -- two neighbours of `u` that miss each other
  obtain ⟨y1, h1, y2, h2, ne12, na⟩ : ∃ y1 ∈ S u, ∃ y2 ∈ S u, y1 ≠ y2 ∧ ¬ F.Adj y1 y2 := by
    by_contra hc
    push Not at hc
    have := cl_le _ SB hc
    omega
  obtain ⟨y1B, a1, d1⟩ := (memS u y1).1 h1
  obtain ⟨y2B, a2, d2⟩ := (memS u y2).1 h2
  obtain ⟨d, hd⟩ := goody y1 y1B
  set B' := (Y \ V).erase y1 with hB'
  have uB : u ∉ B' := fun m => (mem_sdiff.1 (mem_of_mem_erase m)).2 uV
  have dB' : deg F B' u + 1 = 2 * n - 2 := by
    rw [← Nu]
    unfold deg
    rw [hB', filter_erase, card_erase_add_one (mem_filter.2 ⟨y1B, a1.symm⟩)]
  obtain ⟨s, sn, sle⟩ : ∃ s < n - 1, ((cls B' d s).filter (F.Adj u)).card ≤ 1 := by
    by_contra hc
    push Not at hc
    have dis : (range (n - 1) : Set ℕ).PairwiseDisjoint
        fun s => (cls B' d s).filter (F.Adj u) := fun a _ b _ ab =>
      disjoint_left.2 fun v ha hb => ab
        ((mem_cls.1 (mem_filter.1 ha).1).2.symm.trans (mem_cls.1 (mem_filter.1 hb).1).2)
    have sm : ∑ s ∈ range (n - 1), ((cls B' d s).filter (F.Adj u)).card ≤ deg F B' u := by
      rw [← card_biUnion dis]
      refine card_le_card fun v hv => ?_
      obtain ⟨s, _, hv⟩ := mem_biUnion.1 hv
      obtain ⟨hv, a⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨(mem_cls.1 hv).1, a⟩
    have := sum_le_sum (s := range (n - 1)) (f := fun _ => 2) fun s hs => hc s (mem_range.1 hs)
    rw [sum_const, card_range, smul_eq_mul] at this
    omega
  obtain ⟨c', x, h', e⟩ := h.swap_core y1B uV uZ a1 d1 (by
    set W := insert u B' with hW
    set V' := insert y1 (V.erase u) with hV'
    have We : W.erase u = B' := by rw [hW, erase_insert uB]
    have uW : u ∈ W := mem_insert_self _ _
    rcases Nat.lt_or_ge ((cls B' d s).filter (F.Adj u)).card 1 with z | o
    · refine ⟨u, uW, d, We.symm ▸ hd.1, We.symm ▸ hd.2.1, We.symm ▸ hd.2.2, fun _ => ⟨s, sn, ?_⟩⟩
      rw [We]
      intro v hv a ev
      have : v ∈ (cls B' d s).filter (F.Adj u) := mem_filter.2 ⟨mem_cls.2 ⟨hv, ev⟩, a⟩
      have := card_pos.2 ⟨v, this⟩
      omega
    obtain ⟨w, hw⟩ := card_eq_one.1 (le_antisymm sle o)
    have wm : w ∈ (cls B' d s).filter (F.Adj u) := hw ▸ mem_singleton_self w
    obtain ⟨wc, uw⟩ := mem_filter.1 wm
    obtain ⟨wB', ws⟩ := mem_cls.1 wc
    have wu : w ≠ u := fun e => uB (e ▸ wB')
    have wW : w ∈ W := mem_insert_of_mem wB'
    refine ⟨w, wW, Function.update d u s, fun v hv => ?_, fun a ha b hb hab => ?_,
      fun q hq => ?_, fun hP => ?_⟩
    · obtain ⟨_, vW⟩ := mem_erase.1 hv
      by_cases vu : v = u
      · rw [vu, Function.update_self]; exact sn
      rw [Function.update_of_ne vu]
      exact hd.1 v ((mem_insert.1 vW).resolve_left vu)
    · have key : ∀ v ∈ W.erase w, v ≠ u → F.Adj u v → d v ≠ s := by
        intro v hv vu a ev
        obtain ⟨vw, vW⟩ := mem_erase.1 hv
        have : v ∈ (cls B' d s).filter (F.Adj u) :=
          mem_filter.2 ⟨mem_cls.2 ⟨(mem_insert.1 vW).resolve_left vu, ev⟩, a⟩
        rw [hw, mem_singleton] at this
        exact vw this
      have inB : ∀ v ∈ W.erase w, v ≠ u → v ∈ B' := fun v hv vu =>
        (mem_insert.1 (mem_of_mem_erase hv)).resolve_left vu
      by_cases au : a = u
      · have bu : b ≠ u := fun e => hab.ne (au.trans e.symm)
        rw [au, Function.update_self, Function.update_of_ne bu]
        exact (key b hb bu (au ▸ hab)).symm
      by_cases bu : b = u
      · rw [bu, Function.update_self, Function.update_of_ne au]
        exact key a ha au (bu ▸ hab.symm)
      rw [Function.update_of_ne au, Function.update_of_ne bu]
      exact hd.2.1 a (inB a ha au) b (inB b hb bu) hab
    · rw [replace_card uW wW wu ws q, We]
      exact hd.2.2 q hq
    · obtain ⟨v, vV', a⟩ := hP
      have wS : w ∈ S u := Sall w (mem_of_mem_erase wB') uw
      have wH := noH w wS
      have wB := mem_of_mem_erase wB'
      refine free_colour (F := F) (Function.update d u s) ?_
      have vY : v ∈ Y := insert_subset (mem_sdiff.1 y1B).1 ((erase_subset _ _).trans hVY) vV'
      have vW : v ∉ W := by
        intro m
        rcases mem_insert.1 vV' with e1 | e1
        · rcases mem_insert.1 m with e2 | e2
          · exact (mem_sdiff.1 y1B).2 (e1.symm.trans e2 ▸ uV)
          · exact (mem_erase.1 e2).1 e1
        · obtain ⟨vu, vV⟩ := mem_erase.1 e1
          rcases mem_insert.1 m with e2 | e2
          · exact vu e2
          · exact (mem_sdiff.1 (mem_of_mem_erase e2)).2 vV
      have WY : W ⊆ Y := insert_subset (hVY uV) ((erase_subset _ _).trans sdiff_subset)
      have sub' : W.erase w ⊆ Y.erase v := fun q hq =>
        mem_erase.2 ⟨fun e => vW (e ▸ mem_of_mem_erase hq), WY (mem_of_mem_erase hq)⟩
      have m1 := deg_mono (F := F) sub' w
      have : deg F (Y.erase v) w + 1 = deg F Y w := by
        unfold deg
        rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨vY, a⟩)]
      have nw := bd.normal w (mem_sdiff.1 wB).1 wH
      rw [if_neg (BZ w wB)] at nw
      omega)
  exact h.no_second h' e y2B uV a2 d2 ne12.symm na

end CliqueFactors.AllM
