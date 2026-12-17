import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Isolate explicit constants A = 2 and c = 1/4 for the 5-AP, 6-AP, and k ≥ 7 steps. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R1_H4_R1

open Real Filter
open scoped BigOperators

/-- The 5-AP spectral step for primes at least three. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q → ZMod q,
      (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

/-- The 6-AP Gowers step for primes at least three. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x =>
      g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x =>
      g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x =>
      g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E

/-- The interval progression step for lengths at least seven. -/
def H3 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R1.H4 := by
  intro h5 h6 hint
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact h5 q hq E
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact h6 q hq E
  · intro k hk
    refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN
    exact hint k hk N hN

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R1_H4_R1
