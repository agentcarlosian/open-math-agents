import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H2_R1
import Mathlib

/-! Fourier extraction by applying the energy identity to an autocorrelation. -/

open scoped BigOperators ComplexConjugate

namespace E142Spectrum

noncomputable section

private lemma cancel_pos_factor {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b :=
  le_of_not_gt fun hh => (not_lt_of_ge h) (mul_lt_mul_of_pos_left hh hc)

private lemma shiftSum {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (a : ZMod q) (F : ZMod q → M) :
    (∑ x : ZMod q, F (a + x)) = ∑ x : ZMod q, F x := by
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun x => a + x
      invFun := fun x => x - a
      left_inv := by intro x; change (a + x) - a = x; ring
      right_inv := by intro x; change a + (x - a) = x; ring }
  exact e.sum_comp F

private def phase (q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ))

private lemma phase_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    phase q (a + b) = phase q a * phase q b := by
  let t : ℂ := 2 * Real.pi * Complex.I
  have ht : Complex.exp t = 1 := Complex.exp_two_pi_mul_I
  have hper (n : ℕ) : Complex.exp ((n : ℂ) * t) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Complex.exp_add, ih, ht, one_mul]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hred (n : ℕ) :
      Complex.exp (t * (n : ℂ) / q) = Complex.exp (t * ((n % q : ℕ) : ℂ) / q) := by
    have hz : ((n % q : ℕ) : ℂ) + (q : ℂ) * ((n / q : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.mod_add_div n q
    have he : t * (n : ℂ) / q =
        t * ((n % q : ℕ) : ℂ) / q + ((n / q : ℕ) : ℂ) * t := by
      rw [← hz]
      field_simp [hq]
    rw [he, Complex.exp_add, hper, mul_one]
  change Complex.exp (t * ((a + b).val : ℂ) / q) =
    Complex.exp (t * (a.val : ℂ) / q) * Complex.exp (t * (b.val : ℂ) / q)
  rw [ZMod.val_add, ← hred, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_bar {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (phase q a) = phase q (-a) := by
  have hi : conj (phase q a) = (phase q a)⁻¹ := by
    unfold phase
    rw [← Complex.exp_neg]
    first | rw [← Complex.exp_conj] | rw [Complex.exp_conj]
    congr 1
    have htwo : conj (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, htwo]
    ring
  have hn : phase q a ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hn
  rw [hi, inv_mul_cancel₀ hn, ← phase_add]
  simp [phase]

private lemma phase_ne {q : ℕ} [NeZero q] (a : ZMod q) (ha : a ≠ 0) :
    phase q a ≠ 1 := by
  intro he
  unfold phase at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  have hv : (a.val : ℂ) = (m : ℂ) * (q : ℂ) := by
    try push_cast at hm
    field_simp [hq] at hm
    linear_combination hm
  have hz : (a.val : ℤ) = m * (q : ℤ) := by exact_mod_cast hv
  apply ha
  simpa using congrArg (fun z : ℤ => (z : ZMod q)) hz

private lemma phase_sum {q : ℕ} [NeZero q] (y : ZMod q) :
    (∑ k : ZMod q, phase q (y * k)) = if y = 0 then (q : ℂ) else 0 := by
  classical
  by_cases hy : y = 0
  · subst y
    simp [phase, ZMod.card]
  · rw [if_neg hy]
    let S : ℂ := ∑ k : ZMod q, phase q (y * k)
    change S = 0
    have hm : phase q y * S = S := calc
      phase q y * S = ∑ k : ZMod q, phase q (y * (1 + k)) := by
        dsimp only [S]
        rw [Finset.mul_sum]
        simp only [mul_add, mul_one, phase_add]
      _ = S := shiftSum 1 (fun k => phase q (y * k))
    have hz : (phase q y - 1) * S = 0 := by linear_combination hm
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (phase_ne y hy))

private def ft {q : ℕ} [NeZero q] (G : ZMod q → ℝ) (k : ZMod q) : ℂ :=
  ∑ x : ZMod q, (G x : ℂ) * phase q (x * k)

private def corr {q : ℕ} [NeZero q] (G : ZMod q → ℝ) (h : ZMod q) : ℝ :=
  ∑ x : ZMod q, G x * G (x + h)

private lemma ft_corr {q : ℕ} [NeZero q] (G : ZMod q → ℝ) (k : ZMod q) :
    ft (corr G) k = ((‖ft G k‖ ^ 2 : ℝ) : ℂ) := by
  classical
  calc
    ft (corr G) k = ∑ x : ZMod q, ∑ h : ZMod q,
        ((G x : ℂ) * (G (x + h) : ℂ)) * phase q (h * k) := by
      unfold ft corr
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
        ((G x : ℂ) * conj (phase q (x * k))) * ((G y : ℂ) * phase q (y * k)) := by
      apply Finset.sum_congr rfl
      intro x _
      let F := fun y : ZMod q =>
        ((G x : ℂ) * conj (phase q (x * k))) * ((G y : ℂ) * phase q (y * k))
      change _ = ∑ y, F y
      rw [← shiftSum x F]
      apply Finset.sum_congr rfl
      intro h _
      dsimp only [F]
      have hh : phase q (h * k) = conj (phase q (x * k)) * phase q ((x + h) * k) := by
        rw [phase_bar, ← phase_add]
        congr 1
        ring
      rw [hh]
      ring
    _ = conj (ft G k) * ft G k := by
      unfold ft
      rw [map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, map_mul, Complex.conj_ofReal]
    _ = _ := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma energy {q : ℕ} [NeZero q] (G : ZMod q → ℝ) :
    (∑ k : ZMod q, ‖ft G k‖ ^ 2) = (q : ℝ) * ∑ x : ZMod q, G x ^ 2 := by
  classical
  have hsum (F : ZMod q → ℝ) :
      (∑ k : ZMod q, ft F k) = (q : ℂ) * (F 0 : ℂ) := by
    unfold ft
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, phase_sum]
    simp [mul_ite, mul_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← ft_corr]
  rw [hsum, Complex.ofReal_mul]
  simp [corr, pow_two]

private lemma shifted_product {q : ℕ} [NeZero q] (D : ZMod q → ℝ) :
    (∑ h : ZMod q, ∑ x : ZMod q, D x * D (x + h)) = (∑ x : ZMod q, D x) ^ 2 := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : ZMod q, D x * (∑ y : ZMod q, D y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, shiftSum x D]
    _ = _ := by rw [← Finset.sum_mul, pow_two]

private lemma extract_freq {q : ℕ} [NeZero q] (G : ZMod q → ℝ)
    (hb : ∀ x, |G x| ≤ 1) :
    ∃ k : ZMod q, (∑ a : ZMod q, ∑ b : ZMod q, ∑ x : ZMod q,
      (G x * G (x + a)) * (G (x + b) * G (x + b + a))) ≤
        (q : ℝ) * ‖ft G k‖ ^ 2 := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i : ZMod q => ‖ft G i‖ ^ 2) Finset.univ_nonempty
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : (∑ i : ZMod q, ‖ft G i‖ ^ 2) ≤ (q : ℝ) ^ 2 := calc
    _ = (q : ℝ) * ∑ x : ZMod q, G x ^ 2 := energy G
    _ ≤ (q : ℝ) * ∑ _x : ZMod q, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      apply Finset.sum_le_sum
      intro x _
      simpa using pow_le_pow_left₀ (abs_nonneg (G x)) (hb x) 2
    _ = _ := by simp [ZMod.card, pow_two]
  have hm : (q : ℝ) * (∑ a : ZMod q, corr G a ^ 2) ≤
      (q : ℝ) * ((q : ℝ) * ‖ft G k‖ ^ 2) := calc
    _ = ∑ i : ZMod q, ‖ft (corr G) i‖ ^ 2 := (energy (corr G)).symm
    _ = ∑ i : ZMod q, ‖ft G i‖ ^ 2 * ‖ft G i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ft_corr]
      simp [Complex.norm_real] <;> ring
    _ ≤ ∑ i : ZMod q, ‖ft G k‖ ^ 2 * ‖ft G i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hk i hi) (sq_nonneg _)
    _ = ‖ft G k‖ ^ 2 * ∑ i : ZMod q, ‖ft G i‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ‖ft G k‖ ^ 2 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by ring
  refine ⟨k, ?_⟩
  calc
    _ = ∑ a : ZMod q, corr G a ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      exact shifted_product (fun x => G x * G (x + a))
    _ ≤ _ := cancel_pos_factor hq hm

end

end E142Spectrum

open E142Spectrum

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H2_R1.H1 := by
  classical
  intro q _ f δ hf g1 g2 g3 g4 hu
  have hprod (u v : ℝ) (hu' : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hu' hv (abs_nonneg v) zero_le_one
  have h₁ (a x : ZMod q) : |g1 a x| ≤ 1 := hprod _ _ (hf x) (hf (x + a))
  have h₂ (a b x : ZMod q) : |g2 a b x| ≤ 1 := hprod _ _ (h₁ a x) (h₁ a (x + b))
  have h₃ (a b c x : ZMod q) : |g3 a b c x| ≤ 1 :=
    hprod _ _ (h₂ a b x) (h₂ a b (x + c))
  have he (a b c : ZMod q) : ∃ k : ZMod q,
      (∑ d : ZMod q, ∑ e : ZMod q, ∑ x : ZMod q,
        g4 a b c d x * g4 a b c d (x + e)) ≤ (q : ℝ) * ‖ft (g3 a b c) k‖ ^ 2 :=
    extract_freq (g3 a b c) (h₃ a b c)
  choose ξ hξ using he
  refine ⟨ξ, ?_⟩
  change (q : ℝ) ^ 5 * δ ≤ ∑ a, ∑ b, ∑ c, ‖ft (g3 a b c) (ξ a b c)‖ ^ 2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply cancel_pos_factor hq
  calc
    _ = (q : ℝ) ^ 6 * δ := by ring
    _ ≤ _ := hu
    _ ≤ ∑ a, ∑ b, ∑ c, (q : ℝ) * ‖ft (g3 a b c) (ξ a b c)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact Finset.sum_le_sum (fun c _ => hξ a b c)
    _ = _ := by simp only [Finset.mul_sum]
