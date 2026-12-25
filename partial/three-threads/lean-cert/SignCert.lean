/-
Kernel-checkable sign certificate for the common separators of the rows D_{n,k}/t (6 <= n <= 127).
Core Lean only. All arithmetic is on `Nat`, which the kernel evaluates with GMP.

One sign test is: a row `c` (coefficients from the highest degree down), a separator `-A/2^e`,
and the expected sign. With d = degree, `evalZ` below is the integer  2^(e*d) * p(-A/2^e).
-/
namespace SignCert

/-- Specification over `Int`: Horner for `2^(e*d) * p(-A/2^e)`, highest coefficient first. -/
def evalZ (A e : Nat) : List Nat → Nat → Int → Int
  | [], _, v => v
  | c :: cs, sh, v => evalZ A e cs (sh + e) (v * (-(A : Int)) + (c : Int) * (2 ^ sh : Nat))

/-- The same value as a difference `p - q` of naturals. -/
def horner (A e : Nat) : List Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, p, q => (p, q)
  | c :: cs, sh, p, q => horner A e cs (sh + e) (q * A + c * 2 ^ sh) (p * A)

theorem horner_spec (A e : Nat) (cs : List Nat) : ∀ (sh p q : Nat),
    evalZ A e cs sh ((p : Int) - q) = ((horner A e cs sh p q).1 : Int) - (horner A e cs sh p q).2 := by
  induction cs with
  | nil => intro sh p q; rfl
  | cons c cs ih =>
    intro sh p q
    have h : ((p : Int) - q) * (-(A : Int)) + (c : Int) * (2 ^ sh : Nat)
        = ((q * A + c * 2 ^ sh : Nat) : Int) - ((p * A : Nat) : Int) := by
      push_cast; grind
    simp only [evalZ, horner]
    rw [h]; exact ih _ _ _

/-- `true`: the value is positive; `false`: negative. -/
def signOK (c : List Nat) (A e : Nat) (pos : Bool) : Bool :=
  match horner A e c 0 0 0 with
  | (p, q) => if pos then Nat.blt q p else Nat.blt p q

theorem signOK_pos {c A e} (h : signOK c A e true = true) : 0 < evalZ A e c 0 0 := by
  have := horner_spec A e c 0 0 0
  simp only [signOK, Nat.blt_eq, ite_true] at h
  simp at this; omega

theorem signOK_neg {c A e} (h : signOK c A e false = true) : evalZ A e c 0 0 < 0 := by
  have := horner_spec A e c 0 0 0
  simp [signOK, Nat.blt_eq] at h
  simp at this; omega

/-- Row `D_{n,k}/t`, `d = n-3`: at the i-th separator (i = 1, 2, …) the sign is `(-1)^(d - i/2)`. -/
def lowerOK (d : Nat) (c : List Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | i, (A, e) :: s => signOK c A e ((d - i / 2) % 2 == 0) && lowerOK d c (i + 1) s

/-- Row `D_{n+1,k'}/t`: the sign is `(-1)^(d + 1 - (i+1)/2)`. -/
def upperOK (d : Nat) (c : List Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | i, (A, e) :: s => signOK c A e ((d + 1 - (i + 1) / 2) % 2 == 0) && upperOK d c (i + 1) s

/-- Separators increase: `-A/2^e < -A'/2^e'`. -/
def increasing : List (Nat × Nat) → Bool
  | (A, e) :: (A', e') :: s => Nat.blt (A' * 2 ^ e) (A * 2 ^ e') && increasing ((A', e') :: s)
  | _ => true

/-- All tests for one row, including its length. -/
def lowerRow (n : Nat) (seps : List (Nat × Nat)) (c : List Nat) : Bool :=
  c.length == n - 2 && lowerOK (n - 3) c 1 seps

def upperRow (n : Nat) (seps : List (Nat × Nat)) (c : List Nat) : Bool :=
  c.length == n - 1 && upperOK (n - 3) c 1 seps

/-- Shape of the separator list. -/
def sepsOK (n : Nat) (seps : List (Nat × Nat)) : Bool :=
  seps.length == 2 * (n - 3) && increasing seps && seps.all (fun s => Nat.blt 0 s.1)

/-- Everything for one `n`. -/
def Certified (n : Nat) (seps : List (Nat × Nat)) (lower upper : List (List Nat)) : Prop :=
  sepsOK n seps = true ∧ (∀ c ∈ lower, lowerRow n seps c = true) ∧
    (∀ c ∈ upper, upperRow n seps c = true)

theorem all_nil {α} {P : α → Prop} : ∀ c ∈ ([] : List α), P c := by intro c h; cases h

theorem all_cons {α} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ c ∈ l, P c) :
    ∀ c ∈ a :: l, P c := by
  intro c hc
  cases hc with
  | head => exact h
  | tail _ hc => exact t c hc

end SignCert
