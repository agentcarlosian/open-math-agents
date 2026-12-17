import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1
import Mathlib

/-!
The derivative-spectrum bound supplies the graph energy estimate needed by the
four-term progression count.

Build prerequisite: the checker must compile the parent module and place its
`.olean` on the search path before checking this file. The reported missing
object file cannot be repaired by changing the proof below the required import.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1_H1_R1

open Real
open scoped BigOperators

def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (δ : ℝ),
    0 ≤ δ → (∀ x, |f x| ≤ 1) →
    (q : ℝ) ^ 3 * δ ≤
      ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    δ ^ 4 * (q : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q,
      (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
        (∑ h : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
      ((α ^ 4 / 8) ^ 8) ^ 4 * (q : ℝ) ^ 3 ≤
        (((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ)) →
    (q : ℝ) ^ 2 * α ^ 4 / 8 ≤
      (((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => p.2 ≠ 0 ∧ p.1 ∈ E ∧ p.1 + p.2 ∈ E ∧
          p.1 + 2 * p.2 ∈ E ∧ p.1 + 3 * p.2 ∈ E)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1.H1 := by
  intro henergy hcount q hq inst E
  dsimp only
  intro hdens hspec
  obtain ⟨ξ, hξ⟩ := hspec
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (by omega : 0 < q)
  have hc : E.card ≤ q := by
    simpa only [ZMod.card] using Finset.card_le_univ E
  have hα₀ : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα₁ : α ≤ 1 := by
    change (E.card : ℝ) / (q : ℝ) ≤ 1
    apply (div_le_iff₀ hqpos).2
    rw [one_mul]
    exact_mod_cast hc
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    apply abs_le.mpr
    by_cases hx : x ∈ E
    · simp only [f, if_pos hx]
      constructor <;> linarith
    · simp only [f, if_neg hx]
      constructor <;> linarith
  have hδ : 0 ≤ (α ^ 4 / 8) ^ 8 := by positivity
  have hadd := henergy q f ξ ((α ^ 4 / 8) ^ 8) hδ hf hξ
  exact hcount q hq E hdens ⟨ξ, hξ, hadd⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1_H1_R1
