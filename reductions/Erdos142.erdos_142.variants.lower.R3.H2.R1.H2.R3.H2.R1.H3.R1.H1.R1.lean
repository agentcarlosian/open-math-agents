import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-! Peel fiberwise additive quadruple energy for the 5-AP U4 derivative spectrum. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1_H1_R1

open Real
open scoped BigOperators

def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q) (δ : ℝ),
    0 ≤ δ →
    (∀ x : ZMod q, |f x| ≤ 1) →
    (q : ℝ) ^ 4 * δ ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    δ ^ 4 * (q : ℝ) ^ 4 ≤
      ∑ h₁ : ZMod q,
        ((Finset.univ.filter (fun r : ZMod q × ZMod q × ZMod q × ZMod q =>
          r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℝ)

def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q → ZMod q,
      ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
      ((α ^ 5 / 10) ^ 16) ^ 4 * (q : ℝ) ^ 4 ≤
        ∑ h₁ : ZMod q,
          ((Finset.univ.filter (fun r : ZMod q × ZMod q × ZMod q × ZMod q =>
            r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℝ)) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1.H1 := by
  intro h1 h2 q hq inst E
  dsimp only
  rintro hE ⟨ξ, hξ⟩
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hc : E.card ≤ q := by
    simpa only [ZMod.card] using (Finset.card_le_univ E)
  have hq0 : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hα0 : 0 ≤ α := by
    dsimp only [α]
    positivity
  have hα1 : α ≤ 1 := by
    apply (div_le_iff₀ hq0).2
    rw [one_mul]
    exact_mod_cast hc
  have hδ : 0 ≤ (α ^ 5 / 10) ^ 16 := by positivity
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := by
    intro x
    apply abs_le.mpr
    by_cases hx : x ∈ E
    · simp only [f, if_pos hx]
      constructor <;> linarith
    · simp only [f, if_neg hx]
      constructor <;> linarith
  have henergy := h1 q f ξ ((α ^ 5 / 10) ^ 16) hδ hf hξ
  exact h2 q hq E hE ⟨ξ, hξ, henergy⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1_H1_R1
