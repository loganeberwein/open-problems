/- Running Lean's verified LRAT checker on the generated formulas. -/
import Book.Sound
import Std.Tactic.BVDecide.LRAT
import Lean.Elab.Term

open Std.Sat Std.Tactic.BVDecide

namespace Book

/-- A binary file as a string literal, one character (U+0000..U+00FF) per byte. -/
elab "include_bytes " s:str : term => do
  let file ← Lean.MonadLog.getFileName
  let some dir := (System.FilePath.mk file).parent | throwError "no parent directory"
  let bytes ← IO.FS.readBinFile (dir / s.getString)
  return Lean.mkStrLit (String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat))

def decode (s : String) : ByteArray :=
  s.foldl (fun b c => b.push c.toNat.toUInt8) ByteArray.empty

def checkCert (D : Nat) (cert : String) : Bool :=
  let b := run base (blocks D)
  wfGates base b.gates &&
    match LRAT.parseLRATProof (decode cert) with
    | .ok p => LRAT.check p (cnfOf b)
    | .error _ => false

def Refuted (D : Nat) : Prop :=
  wfGates base (run base (blocks D)).gates = true ∧ (formula D).Unsat

theorem checkCert_sound {D cert} (h : checkCert D cert = true) : Refuted D := by
  unfold checkCert at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · exact LRAT.check_sound _ _ h2
  · exact Bool.noConfusion h2

end Book
