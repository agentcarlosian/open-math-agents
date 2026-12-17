import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-! Embed interval k-AP problems into ZMod q via a Bertrand prime without wraparound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ),
    2 ≤ k → 3 ≤ N → S ⊆ Finset.Icc 1 N →
    ∃ (q : ℕ), q.Prime ∧ 2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      E.card = S.card ∧
      ((∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ q : ℕ, 7 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    ((q : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * Real.log (Real.log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hk N hN S hS hdens
  rcases h1 k N S (by omega) hN hS with ⟨q, hq_prime, hq_gt, hq_le, hEcard, hlift⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq7 : 7 ≤ q := by omega
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  change E.card = S.card at hEcard
  have hscale : (q : ℝ) / 4 ≤ (N : ℝ) := by
    have h : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hq_le
    linarith
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hNq : (N : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show N ≤ q by omega)
  have hone : 1 ≤ Real.log (N : ℝ) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hNpos]
    have he : Real.exp 1 < 3 := by
      first
      | exact Real.exp_one_lt_three
      | linarith [Real.exp_one_lt_d9]
    exact he.le.trans hN3
  have hlog : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log hNpos hNq)
  have hpow : Real.log (Real.log (N : ℝ)) ^ (2 : ℝ) ≤
      Real.log (Real.log (q : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (Real.log_nonneg hone) hlog (by norm_num)
  have hexp : Real.exp (-(1 / 4 : ℝ) * Real.log (Real.log (q : ℝ)) ^ (2 : ℝ)) ≤
      Real.exp (-(1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) ^ (2 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (by norm_num))
  apply hlift
  apply h2 k hk q hq7 E
  calc
    _ ≤ (N : ℝ) * Real.exp (-(1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) ^ (2 : ℝ)) :=
      mul_le_mul hscale hexp (Real.exp_pos _).le (by positivity)
    _ < (S.card : ℝ) := hdens
    _ = (E.card : ℝ) := by rw [hEcard]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1
