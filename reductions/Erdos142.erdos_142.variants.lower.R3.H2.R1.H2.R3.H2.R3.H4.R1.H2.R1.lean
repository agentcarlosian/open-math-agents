import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1
import Mathlib

/-! Peel the Parseval L-infinity extraction of a large U5 derivative spectrum on ZMod q. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H2_R1

open Real
open scoped BigOperators

def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) (δ : ℝ),
    (∀ x : ZMod q, |f x| ≤ 1) →
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    (q : ℝ) ^ 6 * δ ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
    ∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
      (q : ℝ) ^ 5 * δ ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q → ZMod q → ZMod q,
      (q : ℝ) ^ 5 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          ‖∑ x : ZMod q, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1.H2 := by
  intro h1 h2 q hq _inst E α f g1 g2 g3 g4 hdens hu5
  have hcard : E.card ≤ q := calc
    E.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ E
    _ = q := ZMod.card q
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have hα0 : 0 ≤ α := by
    change 0 ≤ (E.card : ℝ) / (q : ℝ)
    positivity
  have hα1 : α ≤ 1 := by
    change (E.card : ℝ) / (q : ℝ) ≤ 1
    apply (div_le_iff₀ hqpos).2
    rw [one_mul]
    exact_mod_cast hcard
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := by
    intro x
    change |(if x ∈ E then (1 : ℝ) else 0) - α| ≤ 1
    by_cases hx : x ∈ E
    · rw [if_pos hx, abs_le]
      constructor <;> linarith
    · rw [if_neg hx, abs_le]
      constructor <;> linarith
  exact h2 q hq E hdens (h1 q f ((α ^ 6 / 12) ^ 32) hf hu5)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H2_R1
