import CliqueFactors.Target5

/-!
# Target 7: the case `m = 2` of the `r = 4` conjecture
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- a set of four vertices which, together with its complement, is independent in `F` -/
theorem equit_of_half (F : SimpleGraph V) (hn : Fintype.card V = 8) (X : Finset V)
    (hX : X.card = 4) (h1 : ∀ a ∈ X, ∀ b ∈ X, ¬ F.Adj a b)
    (h2 : ∀ a ∉ X, ∀ b ∉ X, ¬ F.Adj a b) : HasEquitable F 2 4 := by
  refine hasEquitable_of_equit (c := fun v => if v ∈ X then 0 else 1) ⟨fun v _ => ?_, ?_, ?_⟩
  · show (if v ∈ X then 0 else 1) < 2
    split_ifs <;> omega
  · intro a _ b _ hab e
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ha, hb] at e
    · exact h1 a ha b hb hab
    · exact h2 a ha b hb hab
  · intro i hi
    have hc : (univ \ X).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have : cls univ (fun v => if v ∈ X then 0 else 1) 0 = X := by
        ext v; rw [mem_cls]; by_cases h : v ∈ X <;> simp [h]
      rw [this, hX]
    · have : cls univ (fun v => if v ∈ X then 0 else 1) 1 = univ \ X := by
        ext v; rw [mem_cls, mem_sdiff]; by_cases h : v ∈ X <;> simp [h]
      rw [this, hc]

/-- the complement form of the case `m = 2` -/
theorem m_two_complement (F : SimpleGraph V) (hn : Fintype.card V = 8)
    (hstar : Star F univ 2) : HasEquitable F 2 4 := by
  obtain ⟨h1, h2⟩ := hstar
  have le2 : ∀ v, deg F univ v ≤ 2 := by
    intro v
    by_contra h
    have h3 := h1 1 le_rfl (by omega)
    have : v ∈ univ.filter fun v => 2 * 2 - 1 ≤ deg F univ v :=
      mem_filter.2 ⟨mem_univ _, by omega⟩
    have := card_pos.2 ⟨v, this⟩
    omega
  have big : ∀ v, 2 ≤ deg F univ v → v ∈ univ.filter fun v => 2 ≤ deg F univ v :=
    fun v h => mem_filter.2 ⟨mem_univ _, h⟩
  set Bg := univ.filter fun v => 2 ≤ deg F univ v with hBg
  -- at most one big vertex: Theorem B
  by_cases hsmall : Bg.card ≤ 1
  · have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v, hv⟩ : ∃ v : V, ∀ u, u ≠ v → u ∉ Bg := by
      rcases Bg.eq_empty_or_nonempty with h | ⟨v, hv⟩
      · exact ⟨Classical.arbitrary V, fun u _ => by rw [h]; exact notMem_empty _⟩
      · exact ⟨v, fun u hu huB => hu (card_le_one.1 hsmall u huB v hv)⟩
    obtain ⟨c, hc⟩ := theorem_B_aux 4 2 (by omega) F v (by omega)
      (by have := le2 v; omega)
      (fun u hu => by
        by_contra h
        exact hv u hu (big u (by omega)))
    exact hasEquitable_of_equit hc
  -- exactly two big vertices
  obtain ⟨u, w, huw, hB⟩ := card_eq_two.1 (show Bg.card = 2 by omega)
  have hu : deg F univ u = 2 := by
    have : u ∈ Bg := by rw [hB]; exact mem_insert_self _ _
    have := (mem_filter.1 this).2
    have := le2 u
    omega
  have hw : deg F univ w = 2 := by
    have : w ∈ Bg := by rw [hB]; exact mem_insert_of_mem (mem_singleton_self _)
    have := (mem_filter.1 this).2
    have := le2 w
    omega
  -- a vertex other than `u`, `w` has at most one neighbour
  have low : ∀ z, z ≠ u → z ≠ w → ∀ p q, F.Adj z p → F.Adj z q → p = q := by
    intro z hzu hzw p q hp hq
    by_contra hpq
    have : ({p, q} : Finset V) ⊆ univ.filter (F.Adj z) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨mem_univ _, hp⟩
      · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨mem_univ _, hq⟩
    have h3 := card_le_card this
    rw [card_pair hpq] at h3
    have := big z h3
    rw [hB, mem_insert, mem_singleton] at this
    exact this.elim hzu hzw
  -- the two neighbours of a big vertex
  have two : ∀ z, deg F univ z = 2 → ∀ p, F.Adj z p →
      ∃ q, q ≠ p ∧ F.Adj z q ∧ ∀ x, F.Adj z x → x = p ∨ x = q := by
    intro z hz p hp
    obtain ⟨a, b, hab, h⟩ := card_eq_two.1 hz
    have mem : ∀ x, F.Adj z x ↔ x = a ∨ x = b := fun x => by
      have := Finset.ext_iff.1 h x
      simpa using this
    rcases (mem p).1 hp with rfl | rfl
    · exact ⟨b, hab.symm, (mem b).2 (Or.inr rfl), fun x hx => (mem x).1 hx⟩
    · exact ⟨a, hab, (mem a).2 (Or.inl rfl), fun x hx => ((mem x).1 hx).symm⟩
  have some_nb : ∀ z, deg F univ z = 2 → ∃ p, F.Adj z p := by
    intro z hz
    have : (univ.filter (F.Adj z)).Nonempty := card_pos.1 (by unfold deg at hz; omega)
    obtain ⟨p, hp⟩ := this
    exact ⟨p, (mem_filter.1 hp).2⟩
  by_cases hadj : F.Adj u w
  · -- the path `a − u − w − b`
    obtain ⟨a, haw, hua, hNu⟩ := two u hu w hadj
    obtain ⟨b, hbu, hwb, hNw⟩ := two w hw u hadj.symm
    have hau : a ≠ u := hua.ne'
    have hbw : b ≠ w := hwb.ne'
    have hab : a ≠ b := by
      rintro rfl
      exact huw (low a hau haw u w hua.symm hwb.symm)
    have na : ∀ x, F.Adj a x → x = u := fun x hx => low a hau haw x u hx hua.symm
    have nb : ∀ x, F.Adj b x → x = w := fun x hx => low b hbu hbw x w hx hwb.symm
    set R := univ \ {a, u, w, b} with hR
    have hRc : R.card = 4 := by
      rw [hR, card_sdiff_of_subset (subset_univ _), card_univ, hn,
        card_insert_of_notMem (by simp [hau, haw, hab]),
        card_insert_of_notMem (by simp [huw, hbu.symm]),
        card_pair hbw.symm]
    have memR : ∀ x, x ∈ R ↔ x ≠ a ∧ x ≠ u ∧ x ≠ w ∧ x ≠ b := fun x => by
      rw [hR, mem_sdiff]; simp [not_or]
    have closed : ∀ x ∈ R, ∀ y, F.Adj x y → y ∈ R := by
      intro x hx y hxy
      obtain ⟨xa, xu, xw, xb⟩ := (memR x).1 hx
      refine (memR y).2 ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [e] at hxy; exact xu (na x hxy.symm)
      · rw [e] at hxy; exact (hNu x hxy.symm).elim xw xa
      · rw [e] at hxy; exact (hNw x hxy.symm).elim xu xb
      · rw [e] at hxy; exact xw (nb x hxy.symm)
    have low' : ∀ x ∈ R, ∀ p q, F.Adj x p → F.Adj x q → p = q := fun x hx =>
      low x ((memR x).1 hx).2.1 ((memR x).1 hx).2.2.1
    -- choose two independent vertices of `R` whose complement in `R` is independent
    obtain ⟨c, hc, e, he, hce, hcn, hother⟩ : ∃ c ∈ R, ∃ e ∈ R, c ≠ e ∧ ¬ F.Adj c e ∧
        ∀ x ∈ R, ∀ y ∈ R, x ≠ c → x ≠ e → y ≠ c → y ≠ e → ¬ F.Adj x y := by
      by_cases hedge : ∃ c ∈ R, ∃ d ∈ R, F.Adj c d
      · obtain ⟨c, hc, d, hd, hcd⟩ := hedge
        have h2R : (R \ {c, d}).card = 2 := by
          have : ({c, d} : Finset V) ⊆ R := by
            intro x hx
            rcases mem_insert.1 hx with rfl | hx
            · exact hc
            · rw [mem_singleton.1 hx]; exact hd
          rw [card_sdiff_of_subset this, card_pair hcd.ne, hRc]
        obtain ⟨e, f, hef, h⟩ := card_eq_two.1 h2R
        have he : e ∈ R \ {c, d} := by rw [h]; exact mem_insert_self _ _
        obtain ⟨heR, hecd⟩ := mem_sdiff.1 he
        rw [mem_insert, mem_singleton, not_or] at hecd
        have hce : ¬ F.Adj c e := fun h => hecd.2 (low' c hc e d h hcd)
        refine ⟨c, hc, e, heR, Ne.symm hecd.1, hce, fun x hx y hy xc xe yc ye hxy => ?_⟩
        have inR : ∀ z ∈ R, z ≠ c → z ≠ e → z = d ∨ z = f := by
          intro z hz zc ze
          by_cases zd : z = d
          · exact Or.inl zd
          have : z ∈ R \ {c, d} := mem_sdiff.2 ⟨hz, by simp [zc, zd]⟩
          rw [h, mem_insert, mem_singleton] at this
          exact Or.inr (this.resolve_left ze)
        have nod : ∀ z, F.Adj d z → z = c := fun z hz => low' d hd z c hz hcd.symm
        rcases inR x hx xc xe with hx' | hx' <;> rcases inR y hy yc ye with hy' | hy'
        · rw [hx', hy'] at hxy; exact hxy.ne rfl
        · rw [hx'] at hxy; exact yc (nod y hxy)
        · rw [hy'] at hxy; exact xc (nod x hxy.symm)
        · rw [hx', hy'] at hxy; exact hxy.ne rfl
      · push Not at hedge
        obtain ⟨c, e, hce, h⟩ : ∃ c e, c ≠ e ∧ ({c, e} : Finset V) ⊆ R := by
          obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq (show 2 ≤ R.card by omega)
          obtain ⟨c, e, hce, rfl⟩ := card_eq_two.1 hsc
          exact ⟨c, e, hce, hs⟩
        have hc : c ∈ R := h (mem_insert_self _ _)
        have he : e ∈ R := h (mem_insert_of_mem (mem_singleton_self _))
        exact ⟨c, hc, e, he, hce, hedge c hc e he, fun x hx y hy _ _ _ _ => hedge x hx y hy⟩
    obtain ⟨ca, cu, cw, cb⟩ := (memR c).1 hc
    obtain ⟨ea, eu, ew, eb⟩ := (memR e).1 he
    have aw : ¬ F.Adj a w := fun h => huw (na w h).symm
    have ac : ∀ x ∈ R, ¬ F.Adj a x ∧ ¬ F.Adj w x ∧ ¬ F.Adj u x ∧ ¬ F.Adj b x := by
      intro x hx
      obtain ⟨_, xu, xw, _⟩ := (memR x).1 hx
      refine ⟨fun h => xu (na x h), fun h => ?_, fun h => ?_, fun h => xw (nb x h)⟩
      · have := (memR x).1 hx; exact (hNw x h).elim this.2.1 this.2.2.2
      · have := (memR x).1 hx; exact (hNu x h).elim this.2.2.1 this.1
    refine equit_of_half F hn {a, w, c, e} ?_ ?_ ?_
    · rw [card_insert_of_notMem (by simp [haw, ca.symm, ea.symm]),
        card_insert_of_notMem (by simp [cw.symm, ew.symm]), card_pair hce]
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy
      all_goals first
        | exact hxy.ne rfl
        | exact aw hxy
        | exact aw hxy.symm
        | exact (ac c hc).1 hxy
        | exact (ac c hc).1 hxy.symm
        | exact (ac e he).1 hxy
        | exact (ac e he).1 hxy.symm
        | exact (ac c hc).2.1 hxy
        | exact (ac c hc).2.1 hxy.symm
        | exact (ac e he).2.1 hxy
        | exact (ac e he).2.1 hxy.symm
        | exact hcn hxy
        | exact hcn hxy.symm
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton, not_or] at hx hy
      have cls3 : ∀ z, z ≠ a → z ≠ w → z = u ∨ z = b ∨ z ∈ R := by
        intro z za zw
        by_cases zu : z = u
        · exact Or.inl zu
        by_cases zb : z = b
        · exact Or.inr (Or.inl zb)
        exact Or.inr (Or.inr ((memR z).2 ⟨za, zu, zw, zb⟩))
      have ub : ¬ F.Adj u b := fun h => (hNu b h).elim hbw hab.symm
      rcases cls3 x hx.1 hx.2.1 with x1 | x1 | x1 <;> rcases cls3 y hy.1 hy.2.1 with y1 | y1 | y1
      · rw [x1, y1] at hxy; exact hxy.ne rfl
      · rw [x1, y1] at hxy; exact ub hxy
      · rw [x1] at hxy; exact (ac y y1).2.2.1 hxy
      · rw [x1, y1] at hxy; exact ub hxy.symm
      · rw [x1, y1] at hxy; exact hxy.ne rfl
      · rw [x1] at hxy; exact (ac y y1).2.2.2 hxy
      · rw [y1] at hxy; exact (ac x x1).2.2.1 hxy.symm
      · rw [y1] at hxy; exact (ac x x1).2.2.2 hxy.symm
      · exact hother x x1 y y1 hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 hxy
  · -- two paths `a − u − b` and `c − w − d`
    obtain ⟨a, hua⟩ := some_nb u hu
    obtain ⟨b, hba, hub, hNu⟩ := two u hu a hua
    obtain ⟨c, hwc⟩ := some_nb w hw
    obtain ⟨d, hdc, hwd, hNw⟩ := two w hw c hwc
    have notw : ∀ x, F.Adj u x → x ≠ w ∧ x ≠ u := fun x hx =>
      ⟨fun e => hadj (e ▸ hx), hx.ne'⟩
    have notu : ∀ x, F.Adj w x → x ≠ u ∧ x ≠ w := fun x hx =>
      ⟨fun e => hadj (e ▸ hx).symm, hx.ne'⟩
    have only : ∀ z x, F.Adj u z → F.Adj z x → x = u := fun z x hz hx =>
      low z (notw z hz).2 (notw z hz).1 x u hx hz.symm
    have only' : ∀ z x, F.Adj w z → F.Adj z x → x = w := fun z x hz hx =>
      low z (notu z hz).1 (notu z hz).2 x w hx hz.symm
    have dis : ∀ x y, F.Adj u x → F.Adj w y → x ≠ y := by
      intro x y hx hy e
      exact huw (only x w hx (e ▸ hy.symm)).symm
    have ac := dis a c hua hwc
    have ad := dis a d hua hwd
    have bc := dis b c hub hwc
    have bd := dis b d hub hwd
    have au := (notw a hua).2
    have aw := (notw a hua).1
    have bu := (notw b hub).2
    have bw := (notw b hub).1
    have cu := (notu c hwc).1
    have cw := (notu c hwc).2
    have du := (notu d hwd).1
    have dw := (notu d hwd).2
    set R := univ \ {u, a, b, w, c, d} with hR
    have hRc : R.card = 2 := by
      rw [hR, card_sdiff_of_subset (subset_univ _), card_univ, hn,
        card_insert_of_notMem (by simp [au.symm, bu.symm, huw, cu.symm, du.symm]),
        card_insert_of_notMem (by simp [hba.symm, aw, ac, ad]),
        card_insert_of_notMem (by simp [bw, bc, bd]),
        card_insert_of_notMem (by simp [cw.symm, dw.symm]),
        card_pair hdc.symm]
    obtain ⟨e, f, hef, hRe⟩ := card_eq_two.1 hRc
    have memR : ∀ x, x ∈ R ↔ x ≠ u ∧ x ≠ a ∧ x ≠ b ∧ x ≠ w ∧ x ≠ c ∧ x ≠ d := fun x => by
      rw [hR, mem_sdiff]; simp [not_or]
    have he : e ∈ R := by rw [hRe]; exact mem_insert_self _ _
    have hf : f ∈ R := by rw [hRe]; exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨eu, ea, eb, ew, ec, ed⟩ := (memR e).1 he
    obtain ⟨fu, fa, fb, fw, fc, fd⟩ := (memR f).1 hf
    -- neighbours of each vertex
    have Na : ∀ x, F.Adj a x → x = u := fun x => only a x hua
    have Nb : ∀ x, F.Adj b x → x = u := fun x => only b x hub
    have Nc : ∀ x, F.Adj c x → x = w := fun x => only' c x hwc
    have Nd : ∀ x, F.Adj d x → x = w := fun x => only' d x hwd
    have Re : ∀ x ∈ R, ∀ y, F.Adj x y → y ∈ R := by
      intro x hx y hxy
      obtain ⟨xu, xa, xb, xw, xc, xd⟩ := (memR x).1 hx
      refine (memR y).2 ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_⟩ <;> rw [h] at hxy
      · exact (hNu x hxy.symm).elim xa xb
      · exact xu (Na x hxy.symm)
      · exact xu (Nb x hxy.symm)
      · exact (hNw x hxy.symm).elim xc xd
      · exact xw (Nc x hxy.symm)
      · exact xw (Nd x hxy.symm)
    refine equit_of_half F hn {u, c, d, e} ?_ ?_ ?_
    · rw [card_insert_of_notMem (by simp [cu.symm, du.symm, eu.symm]),
        card_insert_of_notMem (by simp [hdc.symm, ec.symm]), card_pair ed.symm]
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      have ue : ¬ F.Adj u e := fun h => (hNu e h).elim ea eb
      rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] at hxy
      all_goals first
        | exact hxy.ne rfl
        | exact ue hxy
        | exact ue hxy.symm
        | exact huw (Nc u hxy)
        | exact huw (Nd u hxy)
        | exact huw (Nc u hxy.symm)
        | exact huw (Nd u hxy.symm)
        | exact dw (Nc d hxy)
        | exact cw (Nd c hxy)
        | exact ew (Nc e hxy)
        | exact ew (Nd e hxy)
        | exact ew (Nc e hxy.symm)
        | exact ew (Nd e hxy.symm)
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton, not_or] at hx hy
      have cls4 : ∀ z, z ≠ u → z ≠ c → z ≠ d → z ≠ e → z = a ∨ z = b ∨ z = w ∨ z = f := by
        intro z zu zc zd ze
        by_cases za : z = a
        · exact Or.inl za
        by_cases zb : z = b
        · exact Or.inr (Or.inl zb)
        by_cases zw : z = w
        · exact Or.inr (Or.inr (Or.inl zw))
        have : z ∈ R := (memR z).2 ⟨zu, za, zb, zw, zc, zd⟩
        rw [hRe, mem_insert, mem_singleton] at this
        exact Or.inr (Or.inr (Or.inr (this.resolve_left ze)))
      have key : ∀ z, z = a ∨ z = b ∨ z = w ∨ z = f → ∀ t, F.Adj z t →
          t = u ∨ t = c ∨ t = d ∨ t = e := by
        intro z hz t ht
        rcases hz with h | h | h | h <;> rw [h] at ht
        · exact Or.inl (Na t ht)
        · exact Or.inl (Nb t ht)
        · rcases hNw t ht with h | h
          exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
        · have := Re f hf t ht
          rw [hRe, mem_insert, mem_singleton] at this
          exact Or.inr (Or.inr (Or.inr (this.resolve_right ht.ne')))
      have := key x (cls4 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2) y hxy
      rcases this with h | h | h | h
      exacts [hy.1 h, hy.2.1 h, hy.2.2.1 h, hy.2.2.2 h]

/-- **Target 7**, `m = 2`: every graph on 8 vertices satisfying the `r = 4` hypothesis has a
`K₄`-factor -/
theorem m_two (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (4 * 2) ≃ V)
    (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 2 e) : HasCliqueFactor G 4 :=
  factor_of_hasEquitable (m_two_complement Gᶜ
    (by rw [← Fintype.card_congr e, Fintype.card_fin])
    ((bkt_iff_star G 4 2 (by omega) e he).1 h))

end CliqueFactors
