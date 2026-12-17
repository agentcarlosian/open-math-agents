import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R2
import Mathlib

/-! Isolate explicit constants A = 2 and c = 1/4 for the 5-AP spectral and k ≥ 6 interval steps. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R2_H3_R1

open Real Filter
open scoped BigOperators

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

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R2.H3 := by
  intro hmod hint
  constructor
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    exact hmod q hq E
  · intro k hk
    refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN
    intro S hS hdens
    exact hint k hk N hN S hS hdens

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R2_H3_R1
