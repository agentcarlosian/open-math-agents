import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H1_R2
import Mathlib

/-!
# Additive energy of a derivative spectrum

Build the prerequisite with
`lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H1_R2`
and include its compiled library directory on the audit compiler's search path.
The required first import cannot load until the parent `.olean` is available.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H1_R2_H3_R1

open Filter Real Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (δ : ℝ),
    0 ≤ δ → (∀ x, |f x| ≤ 1) →
    (q : ℝ) ^ 3 * δ ≤
      ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    δ ^ 4 * (q : ℝ) ^ 3 ≤
      (((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ)

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q,
        ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
        ((α ^ 4 / 8) ^ 8) ^ 4 * (q : ℝ) ^ 3 ≤
          (((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℝ)) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H1_R2.H3 := by
  intro hspec hprog
  obtain ⟨A, c, hA, hc, hev⟩ := hprog
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with q hq
  intro inst E
  dsimp only
  intro hE hs
  obtain ⟨ξ, hξ⟩ := hs
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hf : ∀ x, |f x| ≤ 1 :=
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H1_R2.balanced_abs_le_one E
  have hδ : 0 ≤ (α ^ 4 / 8) ^ 8 := by positivity
  exact hq E hE ⟨ξ, hξ, hspec q f ξ ((α ^ 4 / 8) ^ 8) hδ hf hξ⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H1_R2_H3_R1
