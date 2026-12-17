import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
Correlation transfer from a bounded-size complex linear combination of degree-(s+1) scalar charts
to a single degree-(s+1) scalar chart by linearity of expectation, triangle inequality, and
averaging over the at most exp y summands (with quadratic budget upgrade K = 2).
-/

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro A s
  refine ⟨2, le_rfl, ?_⟩
  intro n y r hyr m c g hm hc hg F _hF hcorr
  have hm_ne : m ≠ 0 := by
    rintro rfl
    have h0 : (𝔼 x : ZMod n, F x * ∑ j : Fin 0, c j * g j x) = 0 := by
      simp
    rw [h0, norm_zero] at hcorr
    exact not_lt_of_ge hcorr (Real.exp_pos (-r))
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hy0 : 0 ≤ y := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have h2 : Real.exp 0 ≤ Real.exp y := by simpa [Real.exp_zero] using h1.trans hm
    exact Real.exp_le_exp.mp h2
  have hsum : (𝔼 x : ZMod n, F x * ∑ j : Fin m, c j * g j x) =
      ∑ j : Fin m, c j * 𝔼 x : ZMod n, F x * g j x := by
    simp_rw [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    ring
  have htri : Real.exp (-r) ≤ ∑ j : Fin m, ‖𝔼 x : ZMod n, F x * g j x‖ := by
    calc Real.exp (-r) ≤ ‖𝔼 x : ZMod n, F x * ∑ j : Fin m, c j * g j x‖ := hcorr
      _ = ‖∑ j : Fin m, c j * 𝔼 x : ZMod n, F x * g j x‖ := by rw [hsum]
      _ ≤ ∑ j : Fin m, ‖c j * 𝔼 x : ZMod n, F x * g j x‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖𝔼 x : ZMod n, F x * g j x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)).trans (by simp)
  have hex : ∃ j : Fin m, Real.exp (-r) / (m : ℝ) ≤ ‖𝔼 x : ZMod n, F x * g j x‖ := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have hlt : ∑ j : Fin m, ‖𝔼 x : ZMod n, F x * g j x‖ <
        ∑ _j : Fin m, (Real.exp (-r) / (m : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne (fun j _ => hall j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_pos_r.ne'] at hlt
    exact not_lt_of_ge htri hlt
  obtain ⟨j, hj⟩ := hex
  refine ⟨g j, ?_, ?_⟩
  · obtain ⟨d, w, P, b, L, hw, hws, hP, hb01, hbsupp, hLip, hcost, hval⟩ := hg j
    refine ⟨d, w, P, b, L, hw, hws, hP, hb01, hbsupp, hLip, ?_, hval⟩
    have hr0 : 0 ≤ r := hy0.trans hyr
    push_cast
    nlinarith
  · have hdiv : Real.exp (-(r + y)) ≤ Real.exp (-r) / (m : ℝ) := by
      rw [neg_add, Real.exp_add, Real.exp_neg y, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hm_pos_r hm
    have hbud : -((r + (2 : ℕ)) ^ 2) ≤ -(r + y) := by
      push_cast
      nlinarith [sq_nonneg (r + 1)]
    exact ((Real.exp_le_exp.mpr hbud).trans hdiv).trans hj
