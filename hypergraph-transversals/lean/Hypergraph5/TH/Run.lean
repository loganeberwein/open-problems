/-
Running the checker on a set of encoder clauses followed by a refutation, and soundness.
The functions used by the kernel are written with recursors and primitive `Nat` operations,
and proved equal to the readable ones.
-/
import Hypergraph5.TH.Enc

namespace TH

/-- The clause with the given literals. -/
def maskL : List ℕ → ℕ → ℕ
  | [], acc => acc
  | l :: ls, acc => force (acc ||| (1 <<< l)) fun acc' => maskL ls acc'

/-! ### Fast versions for the kernel -/

noncomputable def fc {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k Nat.zero) (fun m => k (Nat.succ m))

theorem fc_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : fc n k = k n := by cases n <;> rfl

noncomputable def getF (d : ℕ) : Tr → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Tr → ℕ → ℕ) (fun t _ => t.val)
    (fun _ ih t i =>
      Tr.casesOn (motive := fun _ => ℕ) t 0
        (fun _ l r => cond (Nat.beq (Nat.mod i 2) 0) (ih l (Nat.div i 2)) (ih r (Nat.div i 2)))) d

theorem getF_eq : ∀ (d : ℕ) (t : Tr) (i : ℕ), getF d t i = Tr.get d t i := by
  intro d
  induction d with
  | zero => intro t i; rfl
  | succ d ih =>
    intro t i
    have e : (Nat.beq (Nat.mod i 2) 0) = (i % 2 == 0) := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]; rfl
    cases t with
    | leaf =>
      have h : ∀ d' j, Tr.get d' .leaf j = 0 := by
        intro d'
        induction d' with
        | zero => intro j; rfl
        | succ d' ih' =>
          intro j
          rw [Tr.get]
          cases j % 2 == 0 <;> exact ih' _
      rw [h]; rfl
    | node w l r =>
      show cond (Nat.beq (Nat.mod i 2) 0) (getF d l (Nat.div i 2)) (getF d r (Nat.div i 2)) = _
      rw [e, ih, ih]; rfl

noncomputable def loopF (d : ℕ) (db : Tr) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih F hs =>
      fc (getF d db (Nat.land hs 131071)) fun C =>
        cond (Nat.beq C 0) false <|
          fc (Nat.xor C (Nat.land C F)) fun R =>
            cond (Nat.beq R 0) true <|
              cond (Nat.beq (Nat.land R (Nat.sub R 1)) 0)
                (fc (Nat.lor F (cond (Nat.beq (Nat.mod R 3) 1) (Nat.shiftLeft R 1)
                    (Nat.shiftRight R 1))) fun F' =>
                  fc (Nat.shiftRight hs 17) fun hs' => ih F' hs')
                false) n

theorem loopF_succ (d : ℕ) (db : Tr) (n F hs : ℕ) : loopF d db (n + 1) F hs =
    (fc (getF d db (Nat.land hs 131071)) fun C =>
      cond (Nat.beq C 0) false <|
        fc (Nat.xor C (Nat.land C F)) fun R =>
          cond (Nat.beq R 0) true <|
            cond (Nat.beq (Nat.land R (Nat.sub R 1)) 0)
              (fc (Nat.lor F (cond (Nat.beq (Nat.mod R 3) 1) (Nat.shiftLeft R 1)
                  (Nat.shiftRight R 1))) fun F' =>
                fc (Nat.shiftRight hs 17) fun hs' => loopF d db n F' hs')
              false) := rfl

theorem beq_eq_natBeq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

theorem loopF_eq (d : ℕ) (db : Tr) : ∀ (n F hs : ℕ), loopF d db n F hs = loop d db n F hs := by
  intro n
  induction n with
  | zero => intro F hs; rfl
  | succ n ih =>
    intro F hs
    rw [loop, loopF_succ]
    simp only [fc_eq, force_eq, getF_eq, beq_eq_natBeq, ih, flip]
    rfl

noncomputable def maskF (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih s acc =>
      fc (Nat.lor acc (Nat.shiftLeft 1 (Nat.land s 131071))) fun acc' =>
        fc (Nat.shiftRight s 17) fun s' => ih s' acc') n

theorem maskF_succ (n s acc : ℕ) : maskF (n + 1) s acc =
    (fc (Nat.lor acc (Nat.shiftLeft 1 (Nat.land s 131071))) fun acc' =>
      fc (Nat.shiftRight s 17) fun s' => maskF n s' acc') := rfl

theorem maskF_eq : ∀ (n s acc : ℕ), maskF n s acc = maskOf n s acc := by
  intro n
  induction n with
  | zero => intro s acc; rfl
  | succ n ih =>
    intro s acc
    rw [maskOf, maskF_succ]
    simp only [fc_eq, force_eq, ih]
    rfl

noncomputable def setF (d : ℕ) : Tr → ℕ → ℕ → Tr :=
  Nat.rec (motive := fun _ => Tr → ℕ → ℕ → Tr)
    (fun t _ v =>
      Tr.casesOn (motive := fun _ => Tr) t (.node v .leaf .leaf) (fun _ l r => .node v l r))
    (fun _ ih t i v =>
      Tr.casesOn (motive := fun _ => Tr) t
        (cond (Nat.beq (Nat.mod i 2) 0)
          ((ih .leaf (Nat.div i 2) v).force fun l => .node 0 l .leaf)
          ((ih .leaf (Nat.div i 2) v).force fun r => .node 0 .leaf r))
        (fun w l r =>
          cond (Nat.beq (Nat.mod i 2) 0)
            ((ih l (Nat.div i 2) v).force fun l' => .node w l' r)
            ((ih r (Nat.div i 2) v).force fun r' => .node w l r'))) d

theorem setF_eq : ∀ (d : ℕ) (t : Tr) (i v : ℕ), setF d t i v = Tr.set d t i v := by
  intro d
  induction d with
  | zero => intro t i v; cases t <;> rfl
  | succ d ih =>
    intro t i v
    have e : (Nat.beq (Nat.mod i 2) 0) = (i % 2 == 0) := by
      rw [beq_eq_natBeq]; rfl
    cases t with
    | leaf =>
      show cond (Nat.beq (Nat.mod i 2) 0)
          ((setF d .leaf (Nat.div i 2) v).force fun l => Tr.node 0 l .leaf)
          ((setF d .leaf (Nat.div i 2) v).force fun r => Tr.node 0 .leaf r) = _
      rw [e, ih]; rfl
    | node w l r =>
      show cond (Nat.beq (Nat.mod i 2) 0)
          ((setF d l (Nat.div i 2) v).force fun l' => Tr.node w l' r)
          ((setF d r (Nat.div i 2) v).force fun r' => Tr.node w l r') = _
      rw [e, ih, ih]; rfl

noncomputable def runF (d : ℕ) (k : Tr → Bool) (steps : List ℕ) : ℕ → Tr → Bool :=
  List.rec (motive := fun _ => ℕ → Tr → Bool) (fun _ db => k db)
    (fun s _ ih id db =>
      fc (Nat.land s 131071) fun nl =>
      fc (Nat.land (Nat.shiftRight s 17) 131071) fun nh =>
      fc (Nat.shiftRight s 34) fun ls =>
      fc (maskF nl ls 0) fun D =>
      fc (Nat.shiftRight s (Nat.add 34 (Nat.mul 17 nl))) fun hs =>
        cond (loopF d db nh D hs)
          (cond (Nat.beq D 0) true <| fc (Nat.add id 1) fun id' =>
            (setF d db id D).force fun db' => ih id' db')
          false) steps

theorem runF_cons (d : ℕ) (k : Tr → Bool) (s : ℕ) (rest : List ℕ) (id : ℕ) (db : Tr) :
    runF d k (s :: rest) id db =
    (fc (Nat.land s 131071) fun nl =>
      fc (Nat.land (Nat.shiftRight s 17) 131071) fun nh =>
      fc (Nat.shiftRight s 34) fun ls =>
      fc (maskF nl ls 0) fun D =>
      fc (Nat.shiftRight s (Nat.add 34 (Nat.mul 17 nl))) fun hs =>
        cond (loopF d db nh D hs)
          (cond (Nat.beq D 0) true <| fc (Nat.add id 1) fun id' =>
            (setF d db id D).force fun db' => runF d k rest id' db')
          false) := rfl

theorem runF_eq (d : ℕ) (k : Tr → Bool) : ∀ (steps : List ℕ) (id : ℕ) (db : Tr),
    runF d k steps id db = runK d k steps id db := by
  intro steps
  induction steps with
  | nil => intro id db; rfl
  | cons s rest ih =>
    intro id db
    rw [runK, runF_cons]
    simp only [fc_eq, force_eq, maskF_eq, loopF_eq, setF_eq, beq_eq_natBeq, ih, Tr.force_eq]
    rfl

noncomputable def maskLF (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun x _ ih acc => fc (Nat.lor acc (Nat.shiftLeft 1 x)) fun acc' => ih acc') l

theorem maskLF_cons (x : ℕ) (xs : List ℕ) (acc : ℕ) : maskLF (x :: xs) acc =
    (fc (Nat.lor acc (Nat.shiftLeft 1 x)) fun acc' => maskLF xs acc') := rfl

theorem maskLF_eq : ∀ (l : List ℕ) (acc : ℕ), maskLF l acc = maskL l acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    rw [maskL, maskLF_cons]
    simp only [fc_eq, force_eq, ih]
    rfl

/-! ### One piece of a refutation

A refutation is cut into pieces, one kernel declaration each.  A piece loads the encoder
clauses it needs (`tags`) and the clauses handed over by the previous piece (`ins`, each
packed as the number of literals followed by the literals), runs its steps, and checks that
the clauses it hands over (`outs`) are the ones at the positions `ids`. -/

/-- The clause stored in a handed-over entry. -/
def entry (e : ℕ) : ℕ := maskOf (e &&& 131071) (e >>> 17) 0

noncomputable def loadTags (P : Par) (d : ℕ) (k : ℕ → Tr → Bool) (tags : List ℕ) :
    ℕ → Tr → Bool :=
  List.rec (motive := fun _ => ℕ → Tr → Bool) k
    (fun t _ ih id db =>
      fc (maskLF (gen P t) 0) fun D =>
      fc (Nat.add id 1) fun id' =>
      (setF d db id D).force fun db' => ih id' db') tags

noncomputable def loadIns (d : ℕ) (k : ℕ → Tr → Bool) (ins : List ℕ) : ℕ → Tr → Bool :=
  List.rec (motive := fun _ => ℕ → Tr → Bool) k
    (fun e _ ih id db =>
      fc (maskF (Nat.land e 131071) (Nat.shiftRight e 17) 0) fun D =>
      fc (Nat.add id 1) fun id' =>
      (setF d db id D).force fun db' => ih id' db') ins

noncomputable def checkOuts (d : ℕ) (db : Tr) (ids : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun outs => List.casesOn (motive := fun _ => Bool) outs true (fun _ _ => false))
    (fun i _ ih outs => List.casesOn (motive := fun _ => Bool) outs false (fun e es =>
      cond (Nat.beq (getF d db i) (maskF (Nat.land e 131071) (Nat.shiftRight e 17) 0))
        (ih es) false)) ids

noncomputable def piece (P : Par) (d : ℕ) (tags ins steps : List ℕ) (k : Tr → Bool) : Bool :=
  loadTags P d (loadIns d (fun id db => runF d k steps id db) ins) tags 1 .leaf

/-- A piece that hands clauses over to the next one. -/
noncomputable def mid (P : Par) (d : ℕ) (tags ins steps ids outs : List ℕ) : Bool :=
  piece P d tags ins steps (fun db => checkOuts d db ids outs)

/-- The piece that derives the empty clause. -/
noncomputable def last (P : Par) (d : ℕ) (tags ins steps : List ℕ) : Bool :=
  piece P d tags ins steps (fun _ => false)

/-! ### Soundness -/

theorem testBit_maskL (l : List ℕ) : ∀ (acc i : ℕ),
    (maskL l acc).testBit i = true ↔ acc.testBit i = true ∨ i ∈ l := by
  induction l with
  | nil => intro acc i; simp [maskL]
  | cons x xs ih =>
    intro acc i
    rw [maskL, force_eq, ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_assoc, eq_comm (a := x)]

theorem good_maskL {P : Par} (M : Model P) (hlen : ∀ c, (cl P c).length ≤ 24) (t : ℕ) :
    Good M.a (maskL (gen P t) 0) := by
  rcases M.good hlen t with h | ⟨y, hy, hv⟩
  · exact Or.inl (by rw [h, maskL])
  · exact Or.inr ⟨y, (testBit_maskL _ _ _).mpr (Or.inr hy), hv⟩

theorem loadTags_false {P : Par} (M : Model P) (hlen : ∀ c, (cl P c).length ≤ 24)
    (d : ℕ) (k : ℕ → Tr → Bool)
    (hk : ∀ id db, db.All (Good M.a) → k id db = true → False) :
    ∀ (tags : List ℕ) (id : ℕ) (db : Tr),
      db.All (Good M.a) → loadTags P d k tags id db = true → False := by
  intro tags
  induction tags with
  | nil => exact hk
  | cons t ts ih =>
    intro id db hdb h
    change (fc (maskLF (gen P t) 0) fun D => fc (Nat.add id 1) fun id' =>
      (setF d db id D).force fun db' => loadTags P d k ts id' db') = true at h
    simp only [fc_eq, maskLF_eq, setF_eq, Tr.force_eq] at h
    exact ih _ _ (Tr.All.set (Or.inl rfl) _ _ _ _ hdb (good_maskL M hlen t)) h

theorem loadIns_false (a : ℕ → Bool) (d : ℕ) (k : ℕ → Tr → Bool)
    (hk : ∀ id db, db.All (Good a) → k id db = true → False) :
    ∀ (ins : List ℕ), (∀ e ∈ ins, Good a (entry e)) → ∀ (id : ℕ) (db : Tr),
      db.All (Good a) → loadIns d k ins id db = true → False := by
  intro ins
  induction ins with
  | nil => intro _; exact hk
  | cons e es ih =>
    intro hins id db hdb h
    change (fc (maskF (Nat.land e 131071) (Nat.shiftRight e 17) 0) fun D =>
      fc (Nat.add id 1) fun id' =>
      (setF d db id D).force fun db' => loadIns d k es id' db') = true at h
    simp only [fc_eq, maskF_eq, setF_eq, Tr.force_eq] at h
    exact ih (fun x hx => hins x (List.mem_cons_of_mem _ hx)) _ _
      (Tr.All.set (Or.inl rfl) _ _ _ _ hdb (hins e List.mem_cons_self)) h

theorem checkOuts_good (a : ℕ → Bool) (d : ℕ) (db : Tr) (hdb : db.All (Good a)) :
    ∀ (ids outs : List ℕ), checkOuts d db ids outs = true → ∀ e ∈ outs, Good a (entry e) := by
  intro ids
  induction ids with
  | nil =>
    intro outs h
    cases outs with
    | nil => exact fun e he => absurd he List.not_mem_nil
    | cons x xs => exact absurd h Bool.false_ne_true
  | cons i is ih =>
    intro outs h
    cases outs with
    | nil => exact absurd h Bool.false_ne_true
    | cons x xs =>
      change cond (Nat.beq (getF d db i) (maskF (Nat.land x 131071) (Nat.shiftRight x 17) 0))
        (checkOuts d db is xs) false = true at h
      by_cases he : Nat.beq (getF d db i) (maskF (Nat.land x 131071) (Nat.shiftRight x 17) 0) = true
      swap
      · rw [Bool.not_eq_true] at he
        rw [he] at h
        exact absurd h Bool.false_ne_true
      rw [he, cond_true] at h
      intro e hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have heq : getF d db i = entry e := by
          rw [Nat.beq_eq] at he
          rw [he, maskF_eq]
          rfl
        rw [← heq, getF_eq]
        exact Tr.All.get (Or.inl rfl) _ _ _ hdb
      · exact ih xs h e hmem

theorem piece_false {P : Par} (M : Model P) (hlen : ∀ c, (cl P c).length ≤ 24)
    {d : ℕ} {tags ins steps : List ℕ} {k : Tr → Bool} (h : piece P d tags ins steps k = true)
    (hins : ∀ e ∈ ins, Good M.a (entry e))
    (hk : ∀ db, db.All (Good M.a) → k db = true → False) : False := by
  refine loadTags_false M hlen d _ (fun id db hdb h' => ?_) tags 1 .leaf trivial h
  refine loadIns_false M.a d _ (fun id db hdb h'' => ?_) ins hins id db hdb h'
  rw [runF_eq] at h''
  exact runK_false M.a d k hk steps id db hdb h''

theorem mid_false {P : Par} (M : Model P) (hlen : ∀ c, (cl P c).length ≤ 24)
    {d : ℕ} {tags ins steps ids outs : List ℕ} (h : mid P d tags ins steps ids outs = true)
    (hins : ∀ e ∈ ins, Good M.a (entry e))
    (next : (∀ e ∈ outs, Good M.a (entry e)) → False) : False :=
  piece_false M hlen h hins fun db hdb hk => next (checkOuts_good M.a d db hdb ids outs hk)

theorem last_false {P : Par} (M : Model P) (hlen : ∀ c, (cl P c).length ≤ 24)
    {d : ℕ} {tags ins steps : List ℕ} (h : last P d tags ins steps = true)
    (hins : ∀ e ∈ ins, Good M.a (entry e)) : False :=
  piece_false M hlen h hins fun _ _ hk => Bool.false_ne_true hk

end TH
