import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @agentcarlosian

/-!
# Unconditional Proof of Masked-Character Localization for Triangular Chart Bumps

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1`: given any `g₀ ∈ A n s q` (`s ≥ 1`, `q ≥ 13`), an additive character
`c : AddChar (ZMod n) ℂ`, a sign/real-imag selector `t : Bool × Bool`, and `F : ZMod n → ℝ` with
`exp (-q) ≤ 𝔼 u, F u * mask(c u) * (g₀ u).re`, prepending one weight-`1` linear coordinate and
applying a 4-piece 1-periodic tent partition of unity on `ℝ / ℤ` produces `g ∈ A n s ((q + 2)^2)`
with `exp (-((q + 2)^2)) ≤ 𝔼 u, F u * (g u).re`.
-/

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Classical

private noncomputable def psi (x : ℝ) : ℝ :=
  (1 + Real.cos (2 * Real.pi * x)) / 2

private noncomputable def tent (x : ℝ) : ℝ :=
  max 0 (1 - 4 * |x|)

private noncomputable def phiMask (r : Fin 4) (x : ℝ) : ℝ :=
  psi (x - (r : ℝ) / 4) * tent x

private lemma psi_mem_Icc (x : ℝ) : psi x ∈ Icc (0 : ℝ) 1 := by
  unfold psi
  have h1 := Real.neg_one_le_cos (2 * Real.pi * x)
  have h2 := Real.cos_le_one (2 * Real.pi * x)
  exact ⟨by linarith, by linarith⟩

private lemma psi_periodic_int (x : ℝ) (k : ℤ) : psi (x + k) = psi x := by
  unfold psi
  have h : 2 * Real.pi * (x + k) = 2 * Real.pi * x + k * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi]

private lemma psi_neg (x : ℝ) : psi (-x) = psi x := by
  unfold psi
  have h : 2 * Real.pi * (-x) = -(2 * Real.pi * x) := by ring
  rw [h, Real.cos_neg]

private lemma psi_lip4 : LipschitzWith 4 psi := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  unfold psi
  have h1 : |(1 + Real.cos (2 * Real.pi * x)) / 2 - (1 + Real.cos (2 * Real.pi * y)) / 2| =
      |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| / 2 := by
    have : (1 + Real.cos (2 * Real.pi * x)) / 2 - (1 + Real.cos (2 * Real.pi * y)) / 2 =
        (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have hcos : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| ≤
      |2 * Real.pi * x - 2 * Real.pi * y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * x) (2 * Real.pi * y)
  have h2 : |2 * Real.pi * x - 2 * Real.pi * y| = (2 * Real.pi) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have habs : 0 ≤ |x - y| := abs_nonneg _
  push_cast
  nlinarith

private lemma tent_mem_Icc (x : ℝ) : tent x ∈ Icc (0 : ℝ) 1 := by
  unfold tent
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (by linarith [abs_nonneg x])

private lemma tent_supp {x : ℝ} (hx : tent x ≠ 0) : |x| ≤ 1 / 4 := by
  unfold tent at hx
  by_contra h
  push Not at h
  have hle : 1 - 4 * |x| ≤ 0 := by linarith
  exact hx (max_eq_left hle)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma tent_lip4 : LipschitzWith 4 tent := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  unfold tent
  have h1 : |max (0 : ℝ) (1 - 4 * |x|) - max 0 (1 - 4 * |y|)| ≤ |(1 - 4 * |x|) - (1 - 4 * |y|)| :=
    abs_max_zero_sub_le (1 - 4 * |x|) (1 - 4 * |y|)
  have h2 : |(1 - 4 * |x|) - (1 - 4 * |y|)| = 4 * abs (|y| - |x|) := by
    have : (1 - 4 * |x|) - (1 - 4 * |y|) = 4 * (|y| - |x|) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h3 : abs (|y| - |x|) ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h3
  push_cast
  linarith

private lemma phiMask_mem_Icc (r : Fin 4) (x : ℝ) : phiMask r x ∈ Icc (0 : ℝ) 1 := by
  unfold phiMask
  have h1 := psi_mem_Icc (x - (r : ℝ) / 4)
  have h2 := tent_mem_Icc x
  exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩

private lemma phiMask_supp (r : Fin 4) {x : ℝ} (hx : phiMask r x ≠ 0) : |x| ≤ 1 / 4 := by
  unfold phiMask at hx
  exact tent_supp (right_ne_zero_of_mul hx)

private lemma phiMask_lip8 (r : Fin 4) : LipschitzWith 8 (phiMask r) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  unfold phiMask
  have hp1 := psi_mem_Icc (x - (r : ℝ) / 4)
  have hp2 := psi_mem_Icc (y - (r : ℝ) / 4)
  have ht1 := tent_mem_Icc x
  have ht2 := tent_mem_Icc y
  have hdp : |psi (x - (r : ℝ) / 4) - psi (y - (r : ℝ) / 4)| ≤ 4 * |x - y| := by
    have h := psi_lip4.dist_le_mul (x - (r : ℝ) / 4) (y - (r : ℝ) / 4)
    simpa [Real.dist_eq, sub_sub_sub_cancel_right] using h
  have hdt : |tent x - tent y| ≤ 4 * |x - y| := by
    simpa [Real.dist_eq] using tent_lip4.dist_le_mul x y
  have hsplit : psi (x - (r : ℝ) / 4) * tent x - psi (y - (r : ℝ) / 4) * tent y =
      (psi (x - (r : ℝ) / 4) - psi (y - (r : ℝ) / 4)) * tent x +
      psi (y - (r : ℝ) / 4) * (tent x - tent y) := by ring
  rw [hsplit]
  calc |(psi (x - (r : ℝ) / 4) - psi (y - (r : ℝ) / 4)) * tent x +
        psi (y - (r : ℝ) / 4) * (tent x - tent y)|
      ≤ |(psi (x - (r : ℝ) / 4) - psi (y - (r : ℝ) / 4)) * tent x| +
        |psi (y - (r : ℝ) / 4) * (tent x - tent y)| := abs_add_le _ _
    _ = |psi (x - (r : ℝ) / 4) - psi (y - (r : ℝ) / 4)| * |tent x| +
        |psi (y - (r : ℝ) / 4)| * |tent x - tent y| := by rw [abs_mul, abs_mul]
    _ ≤ (4 * |x - y|) * 1 + 1 * (4 * |x - y|) := by
        rw [abs_of_nonneg ht1.1, abs_of_nonneg hp2.1]
        have ha : |psi (x - (r : ℝ) / 4) - psi (y - (r : ℝ) / 4)| * tent x ≤ (4 * |x - y|) * 1 :=
          mul_le_mul hdp ht1.2 ht1.1 (by positivity)
        have hb : psi (y - (r : ℝ) / 4) * |tent x - tent y| ≤ 1 * (4 * |x - y|) :=
          mul_le_mul hp2.2 hdt (abs_nonneg _) (by positivity)
        linarith
    _ = (8 : ℝ≥0) * |x - y| := by push_cast; ring

private lemma tent_partition_of_unity (x : ℝ) :
    (∑ r : Fin 4, ∑' k : ℤ, tent ((k : ℝ) - (x - (r : ℝ) / 4))) = 1 := by
  let m : ℤ := ⌊4 * x⌋
  let δ : ℝ := 4 * x - (m : ℝ)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (Int.floor_le (4 * x))
  have hδ1 : δ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (4 * x))
  let q₀ : ℤ := m / 4
  let r₀ : Fin 4 := ⟨(m % 4).toNat, by
    have h1 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
    have h2 : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
    omega⟩
  have hm0 : 4 * q₀ + (r₀.val : ℤ) = m := by
    have h1 : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
    have h2 := Int.mul_ediv_add_emod m 4
    have hr : (r₀.val : ℤ) = m % 4 := Int.toNat_of_nonneg h1
    dsimp [q₀]; omega
  let q₁ : ℤ := (m + 1) / 4
  let r₁ : Fin 4 := ⟨((m + 1) % 4).toNat, by
    have h1 : 0 ≤ (m + 1) % 4 := Int.emod_nonneg (m + 1) (by decide)
    have h2 : (m + 1) % 4 < 4 := Int.emod_lt_of_pos (m + 1) (by decide)
    omega⟩
  have hm1 : 4 * q₁ + (r₁.val : ℤ) = m + 1 := by
    have h1 : 0 ≤ (m + 1) % 4 := Int.emod_nonneg (m + 1) (by decide)
    have h2 := Int.mul_ediv_add_emod (m + 1) 4
    have hr : (r₁.val : ℤ) = (m + 1) % 4 := Int.toNat_of_nonneg h1
    dsimp [q₁]; omega
  have hr_ne : r₀ ≠ r₁ := by
    intro heq
    have hv : (r₀.val : ℤ) = (r₁.val : ℤ) := by exact_mod_cast congrArg Fin.val heq
    omega
  have hval_r0 : (∑' k : ℤ, tent ((k : ℝ) - (x - (r₀ : ℝ) / 4))) = 1 - δ := by
    rw [tsum_eq_single q₀]
    · unfold tent
      have harg : (q₀ : ℝ) - (x - (r₀ : ℝ) / 4) = -δ / 4 := by
        have hm0R : 4 * (q₀ : ℝ) + (r₀ : ℝ) = (m : ℝ) := by exact_mod_cast hm0
        dsimp [δ]; linarith
      rw [harg, abs_div, abs_neg, abs_of_nonneg hδ0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : 1 - 4 * (δ / 4) = 1 - δ := by ring
      rw [this, max_eq_right (by linarith)]
    · intro k hk
      unfold tent
      have hdiff : |(k : ℝ) - (x - (r₀ : ℝ) / 4)| ≥ 1 / 4 := by
        have h4 : 4 * ((k : ℝ) - (x - (r₀ : ℝ) / 4)) = ((4 * k + r₀.val - m : ℤ) : ℝ) - δ := by
          push_cast; dsimp [δ]; ring
        have hne : 4 * k + (r₀.val : ℤ) ≠ m := by omega
        have hcases : 4 * k + (r₀.val : ℤ) - m ≥ 4 ∨ 4 * k + (r₀.val : ℤ) - m ≤ -4 := by omega
        rcases hcases with hge | hle
        · have hgeR : (4 : ℝ) ≤ ((4 * k + r₀.val - m : ℤ) : ℝ) := by exact_mod_cast hge
          have hpos : 1 ≤ 4 * ((k : ℝ) - (x - (r₀ : ℝ) / 4)) := by linarith
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hleR : ((4 * k + r₀.val - m : ℤ) : ℝ) ≤ -4 := by exact_mod_cast hle
          have hneg : 4 * ((k : ℝ) - (x - (r₀ : ℝ) / 4)) ≤ -1 := by linarith
          rw [abs_of_nonpos (by linarith)]; linarith
      exact max_eq_left (by linarith)
  have hval_r1 : (∑' k : ℤ, tent ((k : ℝ) - (x - (r₁ : ℝ) / 4))) = δ := by
    rw [tsum_eq_single q₁]
    · unfold tent
      have harg : (q₁ : ℝ) - (x - (r₁ : ℝ) / 4) = (1 - δ) / 4 := by
        have hm1R : 4 * (q₁ : ℝ) + (r₁ : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm1
        dsimp [δ]; linarith
      rw [harg, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : 1 - 4 * ((1 - δ) / 4) = δ := by ring
      rw [this, max_eq_right hδ0]
    · intro k hk
      unfold tent
      have hdiff : |(k : ℝ) - (x - (r₁ : ℝ) / 4)| ≥ 1 / 4 := by
        have h4 : 4 * ((k : ℝ) - (x - (r₁ : ℝ) / 4)) = ((4 * k + r₁.val - m : ℤ) : ℝ) - δ := by
          push_cast; dsimp [δ]; ring
        have hcases : 4 * k + (r₁.val : ℤ) - m ≥ 5 ∨ 4 * k + (r₁.val : ℤ) - m ≤ -3 := by omega
        rcases hcases with hge | hle
        · have hgeR : (5 : ℝ) ≤ ((4 * k + r₁.val - m : ℤ) : ℝ) := by exact_mod_cast hge
          have hpos : 1 ≤ 4 * ((k : ℝ) - (x - (r₁ : ℝ) / 4)) := by linarith
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hleR : ((4 * k + r₁.val - m : ℤ) : ℝ) ≤ -3 := by exact_mod_cast hle
          have hneg : 4 * ((k : ℝ) - (x - (r₁ : ℝ) / 4)) ≤ -1 := by linarith
          rw [abs_of_nonpos (by linarith)]; linarith
      exact max_eq_left (by linarith)
  have hval_other : ∀ r : Fin 4, r ≠ r₀ → r ≠ r₁ →
      (∑' k : ℤ, tent ((k : ℝ) - (x - (r : ℝ) / 4))) = 0 := by
    intro r hne0 hne1
    have hzero : ∀ k : ℤ, tent ((k : ℝ) - (x - (r : ℝ) / 4)) = 0 := by
      intro k
      unfold tent
      have hv0 : (r.val : ℤ) ≠ (r₀.val : ℤ) := fun h => hne0 (Fin.ext (by omega))
      have hv1 : (r.val : ℤ) ≠ (r₁.val : ℤ) := fun h => hne1 (Fin.ext (by omega))
      have h4 : 4 * ((k : ℝ) - (x - (r : ℝ) / 4)) = ((4 * k + r.val - m : ℤ) : ℝ) - δ := by
        push_cast; dsimp [δ]; ring
      have hcases : 4 * k + (r.val : ℤ) - m ≥ 2 ∨ 4 * k + (r.val : ℤ) - m ≤ -1 := by
        have h0 : 4 * k + (r.val : ℤ) ≠ m := by omega
        have h1 : 4 * k + (r.val : ℤ) ≠ m + 1 := by omega
        omega
      have hdiff : |(k : ℝ) - (x - (r : ℝ) / 4)| ≥ 1 / 4 := by
        rcases hcases with hge | hle
        · have hgeR : (2 : ℝ) ≤ ((4 * k + r.val - m : ℤ) : ℝ) := by exact_mod_cast hge
          have hpos : 1 ≤ 4 * ((k : ℝ) - (x - (r : ℝ) / 4)) := by linarith
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hleR : ((4 * k + r.val - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
          have hneg : 4 * ((k : ℝ) - (x - (r : ℝ) / 4)) ≤ -1 := by linarith
          rw [abs_of_nonpos (by linarith)]; linarith
      exact max_eq_left (by linarith)
    simp [hzero]
  have hsum : (∑ r : Fin 4, ∑' k : ℤ, tent ((k : ℝ) - (x - (r : ℝ) / 4))) =
      (∑' k : ℤ, tent ((k : ℝ) - (x - (r₀ : ℝ) / 4))) +
      (∑' k : ℤ, tent ((k : ℝ) - (x - (r₁ : ℝ) / 4))) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({r₀, r₁} : Finset (Fin 4)))]
    · rw [Finset.sum_pair hr_ne]
    · intro r _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hval_other r hnot.1 hnot.2
  rw [hsum, hval_r0, hval_r1]
  ring

private lemma phiMask_sum_eq_psi (x : ℝ) :
    (∑ r : Fin 4, ∑' k : ℤ, phiMask r ((k : ℝ) - (x - (r : ℝ) / 4))) = psi x := by
  have hterm : ∀ (r : Fin 4) (k : ℤ),
      phiMask r ((k : ℝ) - (x - (r : ℝ) / 4)) = psi x * tent ((k : ℝ) - (x - (r : ℝ) / 4)) := by
    intro r k
    unfold phiMask
    have harg : (k : ℝ) - (x - (r : ℝ) / 4) - (r : ℝ) / 4 = -x + (k : ℝ) := by ring
    rw [harg, psi_periodic_int, psi_neg]
  simp_rw [hterm, tsum_mul_left, ← Finset.mul_sum, tent_partition_of_unity, mul_one]

private lemma addChar_mask_eq_psi {n : ℕ+} (c : AddChar (ZMod n) ℂ) (t : Bool × Bool) :
    ∃ α θ : ℝ, ∀ u : ZMod n,
      ((1 + (if t.2 then 1 else -1) * (if t.1 then (c u).re else (c u).im)) / 2) =
        psi (α * (u.val : ℝ) + θ) := by
  have : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  have hpow : (c 1) ^ (n : ℕ) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have h0 : (n : ℕ) • (1 : ZMod n) = 0 := by simp
    rw [h0, AddChar.map_zero_eq_one]
  have hnorm : ‖c 1‖ = 1 := by
    have hn : ‖c 1‖ ^ (n : ℕ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖c 1‖ := norm_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖c 1‖ ^ (n : ℕ) < 1 ^ (n : ℕ) := pow_lt_pow_left₀ hlt hnn n.pos.ne'
      rw [hn, one_pow] at this
      exact lt_irrefl _ this
    · have : (1 : ℝ) ^ (n : ℕ) < ‖c 1‖ ^ (n : ℕ) := pow_lt_pow_left₀ hgt (by norm_num) n.pos.ne'
      rw [hn, one_pow] at this
      exact lt_irrefl _ this
  let α : ℝ := Complex.arg (c 1) / (2 * Real.pi)
  have hc1 : c 1 = Complex.exp (2 * Real.pi * α * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (c 1)
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    have harg : (2 * Real.pi * α : ℂ) * Complex.I = (Complex.arg (c 1) : ℂ) * Complex.I := by
      have hR : 2 * Real.pi * α = Complex.arg (c 1) := by
        dsimp [α]; field_simp [Real.pi_ne_zero]
      exact_mod_cast congrArg (fun z : ℝ => (z : ℂ) * Complex.I) hR
    rw [← h, harg]
  have hcu : ∀ u : ZMod n, c u = Complex.exp ((2 * Real.pi * (α * (u.val : ℝ)) : ℝ) * Complex.I) := by
    intro u
    have hu : u = u.val • (1 : ZMod n) := by simp
    conv_lhs => rw [hu]
    rw [AddChar.map_nsmul_eq_pow, hc1, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hre : ∀ u : ZMod n, (c u).re = Real.cos (2 * Real.pi * (α * (u.val : ℝ))) := by
    intro u
    rw [hcu u, Complex.exp_ofReal_mul_I_re]
  have him : ∀ u : ZMod n, (c u).im = Real.sin (2 * Real.pi * (α * (u.val : ℝ))) := by
    intro u
    rw [hcu u, Complex.exp_ofReal_mul_I_im]
  rcases t with ⟨b1, b2⟩
  cases b1 <;> cases b2
  · refine ⟨α, 1 / 4, fun u => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, him u, psi]
    have h : 2 * Real.pi * (α * (u.val : ℝ) + 1 / 4) = 2 * Real.pi * (α * (u.val : ℝ)) + Real.pi / 2 := by ring
    rw [h, Real.cos_add_pi_div_two]; ring
  · refine ⟨α, -(1 / 4), fun u => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, him u, psi]
    have h : 2 * Real.pi * (α * (u.val : ℝ) + -(1 / 4)) = 2 * Real.pi * (α * (u.val : ℝ)) - Real.pi / 2 := by ring
    rw [h, Real.cos_sub_pi_div_two]; ring
  · refine ⟨α, 1 / 2, fun u => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hre u, psi]
    have h : 2 * Real.pi * (α * (u.val : ℝ) + 1 / 2) = 2 * Real.pi * (α * (u.val : ℝ)) + Real.pi := by ring
    rw [h, Real.cos_add_pi]; ring
  · refine ⟨α, 0, fun u => ?_⟩
    simp only [↓reduceIte, hre u, psi, add_zero]; ring

private lemma tri_unique_local (d : ℕ) (Pf : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (z z' : Fin d → ℤ)
    (hz : φ (fun i => (z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))) ≠ 0)
    (hz' : φ (fun i => (z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))) ≠ 0) : z = z' := by
  have key : ∀ m : ℕ, ∀ i : Fin d, i.val < m → z i = z' i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      have pre : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
          (fun j : Fin i.val => z' (j.castLE i.isLt.le)) := by
        funext j
        apply ih
        have := j.isLt
        simp only [Fin.val_castLE]
        omega
      have h1 : |(z i : ℝ) - Pf i (fun j => z (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz i
      have h2 : |(z' i : ℝ) - Pf i (fun j => z' (j.castLE i.isLt.le))| ≤ 1 / 4 := hs _ hz' i
      rw [pre] at h1
      rw [abs_le] at h1 h2
      have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
      have h5 := Int.abs_lt_one_iff.mp h4
      omega
  funext i
  exact key (i.val + 1) i (Nat.lt_succ_self _)

private lemma tsum_cons_mul {d : ℕ} (f : ℤ → ℝ) (g : (Fin d → ℤ) → ℝ)
    (hf : ∀ a b, f a ≠ 0 → f b ≠ 0 → a = b)
    (hg : ∀ u v, g u ≠ 0 → g v ≠ 0 → u = v) :
    (∑' z : Fin (d + 1) → ℤ, f (z 0) * g (Fin.tail z)) = (∑' k : ℤ, f k) * (∑' z : Fin d → ℤ, g z) := by
  by_cases h1 : ∃ k₀, f k₀ ≠ 0
  · obtain ⟨k₀, hk₀⟩ := h1
    by_cases h2 : ∃ z₀, g z₀ ≠ 0
    · obtain ⟨z₀, hz₀⟩ := h2
      have hL : (∑' z : Fin (d + 1) → ℤ, f (z 0) * g (Fin.tail z)) = f k₀ * g z₀ := by
        rw [tsum_eq_single (Fin.cons k₀ z₀)]
        · simp
        · intro z hz
          by_contra hne
          have h0 : z 0 = k₀ := hf _ _ (left_ne_zero_of_mul hne) hk₀
          have ht : Fin.tail z = z₀ := hg _ _ (right_ne_zero_of_mul hne) hz₀
          apply hz
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j; simpa [Fin.tail] using congrFun ht j
      have hR1 : (∑' k : ℤ, f k) = f k₀ :=
        tsum_eq_single k₀ (fun k hk => by_contra fun hne => hk (hf k k₀ hne hk₀))
      have hR2 : (∑' z : Fin d → ℤ, g z) = g z₀ :=
        tsum_eq_single z₀ (fun z hz => by_contra fun hne => hz (hg z z₀ hne hz₀))
      rw [hL, hR1, hR2]
    · push Not at h2
      simp [h2]
  · push Not at h1
    simp [h1]

private lemma linear_mem_restrictSupport {W : Unit ⊕ Fin 0 → ℕ} (hW : W (Sum.inl ()) = 1) (c α : ℝ) :
    (MvPolynomial.C c + MvPolynomial.C α * MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin 0) ℝ) ∈
      MvPolynomial.restrictSupport ℝ {m | Finsupp.weight W m ≤ 1} := by
  apply Submodule.add_mem
  · rw [MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    rw [MvPolynomial.C_apply] at hm
    have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm0
    simp
  · have heq : (MvPolynomial.C α * MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin 0) ℝ) =
        MvPolynomial.monomial (Finsupp.single (Sum.inl ()) 1) α := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), pow_one]
    rw [heq, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hm1 : m = Finsupp.single (Sum.inl ()) 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm1
    change Finsupp.weight W (Finsupp.single (Sum.inl ()) 1) ≤ 1
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    simp [hW]

private lemma rename_mem_restrictSupport {j : ℕ} {W : Unit ⊕ Fin j → ℕ} {W' : Unit ⊕ Fin (j + 1) → ℕ}
    {bound : ℕ} (hW : ∀ x, W' (Sum.map id Fin.succ x) = W x)
    {p : MvPolynomial (Unit ⊕ Fin j) ℝ}
    (hp : p ∈ MvPolynomial.restrictSupport ℝ {m | Finsupp.weight W m ≤ bound}) :
    MvPolynomial.rename (Sum.map id Fin.succ) p ∈
      MvPolynomial.restrictSupport ℝ {m | Finsupp.weight W' m ≤ bound} := by
  rw [MvPolynomial.mem_restrictSupport_iff] at hp ⊢
  intro m hm
  have hinj : Function.Injective (Sum.map (id : Unit → Unit) (Fin.succ : Fin j → Fin (j + 1))) :=
    Function.Injective.sumMap Function.injective_id (Fin.succ_injective _)
  rw [MvPolynomial.support_rename_of_injective hinj] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have hmem0 : Finsupp.weight W m₀ ≤ bound := hp hm₀
  change Finsupp.weight W' (Finsupp.mapDomain (Sum.map id Fin.succ) m₀) ≤ bound
  have hwt : Finsupp.weight W' (Finsupp.mapDomain (Sum.map id Fin.succ) m₀) = Finsupp.weight W m₀ := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj]
    apply Finsupp.sum_congr
    intro x _
    rw [hW x]
  rw [hwt]
  exact hmem0

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro n s hs q hq v hv c t F hcorr
  obtain ⟨d, w, P, b, L, hw, hws, hP, hb01, hbsupp, hLip, hcost, hv_eq⟩ := hv
  obtain ⟨α, θ, hmask⟩ := addChar_mask_eq_psi c t
  let g_piece : Fin 4 → ZMod n → ℂ := fun r u =>
    (((∑' k : ℤ, phiMask r ((k : ℝ) - (α * (u.val : ℝ) + θ - (r : ℝ) / 4))) * (v u).re : ℝ) : ℂ)
  have hsum_piece : ∀ u : ZMod n,
      (∑ r : Fin 4, (g_piece r u).re) =
        ((1 + (if t.2 then 1 else -1) * (if t.1 then (c u).re else (c u).im)) / 2) * (v u).re := by
    intro u
    simp only [g_piece, Complex.ofReal_re, ← Finset.sum_mul, phiMask_sum_eq_psi, hmask u]
  have hsum_exp : (∑ r : Fin 4, 𝔼 u : ZMod n, F u * (g_piece r u).re) =
      𝔼 u : ZMod n, F u * ((1 + (if t.2 then 1 else -1) * (if t.1 then (c u).re else (c u).im)) / 2) * (v u).re := by
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl (fun u _ => ?_)
    rw [← Finset.mul_sum, hsum_piece u, mul_assoc]
  have hex_r : ∃ r : Fin 4, exp (-q) / 4 ≤ 𝔼 u : ZMod n, F u * (g_piece r u).re := by
    by_contra hno
    push Not at hno
    have hlt : (∑ r : Fin 4, 𝔼 u : ZMod n, F u * (g_piece r u).re) < ∑ _r : Fin 4, (exp (-q) / 4) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hno r)
    rw [hsum_exp] at hlt
    have hsum4 : (∑ _r : Fin 4, (exp (-q) / 4)) = exp (-q) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum4] at hlt
    linarith
  obtain ⟨r, hr⟩ := hex_r
  refine ⟨g_piece r, ?_, ?_⟩
  · -- Show g_piece r ∈ A n s ((q + 2) ^ 2)
    let w' : Fin (d + 1) → ℕ := Fin.cons 1 w
    have hw'_mono : Monotone w' := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => le_refl 1) (fun j' _ => ?_) j
        simpa [w'] using (hws j').1
      · refine Fin.cases (fun hij => absurd hij (by simp)) (fun j' hij => ?_) j
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        simpa [w'] using hw hij'
    have hw'_Icc : ∀ i, w' i ∈ Icc 1 s := by
      intro i
      refine Fin.cases ⟨le_refl 1, hs⟩ (fun j => ?_) i
      simpa [w'] using hws j
    let P' : (i : Fin (d + 1)) → MvPolynomial (Unit ⊕ Fin i) ℝ := fun i =>
      Fin.cases
        (MvPolynomial.C (θ - (r : ℝ) / 4) + MvPolynomial.C α * MvPolynomial.X (Sum.inl ()))
        (fun j => MvPolynomial.rename (Sum.map id Fin.succ) (P j))
        i
    have hP'_supp : ∀ i : Fin (d + 1), P' i ∈ restrictSupport ℝ
        {m | Finsupp.weight (Sum.elim 1 (fun j => w' (j.castLE i.isLt.le))) m ≤ w' i} := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact linear_mem_restrictSupport rfl (θ - (r : ℝ) / 4) α
      · exact rename_mem_restrictSupport (fun x => by cases x <;> rfl) (hP j)
    let b' : (Fin (d + 1) → ℝ) → ℝ := fun z => phiMask r (z 0) * b (Fin.tail z)
    have hb'_01 : ∀ z, b' z ∈ Icc 0 1 := by
      intro z
      have h1 := phiMask_mem_Icc r (z 0)
      have h2 := hb01 (Fin.tail z)
      exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
    have hb'_supp : ∀ z, b' z ≠ 0 → ∀ i, |z i| ≤ 1 / 4 := by
      intro z hz i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact phiMask_supp r (left_ne_zero_of_mul hz)
      · exact hbsupp (Fin.tail z) (right_ne_zero_of_mul hz) j
    have hb'_lip : LipschitzWith (L + 8) b' := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have h0 : dist (x 0) (y 0) ≤ dist x y := dist_le_pi_dist x y 0
      have ht : dist (Fin.tail x) (Fin.tail y) ≤ dist x y := by
        rw [dist_pi_le_iff dist_nonneg]
        intro j
        exact dist_le_pi_dist x y j.succ
      have hp1 := phiMask_mem_Icc r (x 0)
      have hp2 := phiMask_mem_Icc r (y 0)
      have hb1 := hb01 (Fin.tail x)
      have hdp : |phiMask r (x 0) - phiMask r (y 0)| ≤ 8 * dist x y := by
        have h := (phiMask_lip8 r).dist_le_mul (x 0) (y 0)
        rw [Real.dist_eq] at h
        have : (8 : ℝ) * dist (x 0) (y 0) ≤ 8 * dist x y := by linarith
        simpa using h.trans this
      have hdb : |b (Fin.tail x) - b (Fin.tail y)| ≤ (L : ℝ) * dist x y := by
        have h := hLip.dist_le_mul (Fin.tail x) (Fin.tail y)
        rw [Real.dist_eq] at h
        have : (L : ℝ) * dist (Fin.tail x) (Fin.tail y) ≤ (L : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left ht L.coe_nonneg
        exact h.trans this
      rw [Real.dist_eq]
      dsimp [b']
      have hsplit : phiMask r (x 0) * b (Fin.tail x) - phiMask r (y 0) * b (Fin.tail y) =
          (phiMask r (x 0) - phiMask r (y 0)) * b (Fin.tail x) +
          phiMask r (y 0) * (b (Fin.tail x) - b (Fin.tail y)) := by ring
      rw [hsplit]
      calc |(phiMask r (x 0) - phiMask r (y 0)) * b (Fin.tail x) +
            phiMask r (y 0) * (b (Fin.tail x) - b (Fin.tail y))|
          ≤ |(phiMask r (x 0) - phiMask r (y 0)) * b (Fin.tail x)| +
            |phiMask r (y 0) * (b (Fin.tail x) - b (Fin.tail y))| := abs_add_le _ _
        _ = |phiMask r (x 0) - phiMask r (y 0)| * |b (Fin.tail x)| +
            |phiMask r (y 0)| * |b (Fin.tail x) - b (Fin.tail y)| := by rw [abs_mul, abs_mul]
        _ ≤ (8 * dist x y) * 1 + 1 * ((L : ℝ) * dist x y) := by
            rw [abs_of_nonneg hb1.1, abs_of_nonneg hp2.1]
            have ha := mul_le_mul hdp hb1.2 hb1.1 (by positivity)
            have hb := mul_le_mul hp2.2 hdb (abs_nonneg _) (by positivity)
            linarith
        _ = ((L + 8 : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    have hcost' : ((d + 1 : ℕ) : ℝ) + Real.log (2 + ((L + 8 : ℝ≥0) : ℝ)) ≤ (q + 2) ^ 2 := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
      have hlog_le : Real.log (2 + ((L + 8 : ℝ≥0) : ℝ)) ≤ Real.log (2 + (L : ℝ)) + Real.log 5 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]
        apply Real.log_le_log (by positivity)
        push_cast; linarith
      have hlog5 : Real.log 5 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        nlinarith
      push_cast at hlog_le ⊢
      nlinarith
    refine ⟨d + 1, w', P', b', L + 8, hw'_mono, hw'_Icc, hP'_supp, hb'_01, hb'_supp, hb'_lip, hcost', ?_⟩
    intro u
    dsimp only [g_piece]
    congr 1
    rw [hv_eq u, Complex.ofReal_re]
    have hpt : ∀ z : Fin (d + 1) → ℤ,
        b' (fun i => (z i : ℝ) - aeval (Sum.elim (fun _ => (u.val : ℝ)) (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P' i)) =
        phiMask r ((z 0 : ℝ) - (α * (u.val : ℝ) + θ - (r : ℝ) / 4)) *
        b (fun j : Fin d => ((Fin.tail z j : ℤ) : ℝ) -
          aeval (Sum.elim (fun _ => (u.val : ℝ)) (fun k => ((Fin.tail z (k.castLE j.isLt.le) : ℤ) : ℝ))) (P j)) := by
      intro z
      dsimp only [b']
      congr 1
      · simp only [P', Fin.cases_zero, map_add, map_mul, aeval_C, aeval_X, Sum.elim_inl,
          Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
        congr 1; ring
      · congr 1
        funext j
        simp only [Fin.tail, P', Fin.cases_succ, MvPolynomial.aeval_rename]
        congr 1
        apply congrArg (fun f => MvPolynomial.aeval f (P j))
        funext x
        cases x with
        | inl _ => rfl
        | inr k => rfl
    simp_rw [hpt]
    exact (tsum_cons_mul
      (fun k : ℤ => phiMask r ((k : ℝ) - (α * (u.val : ℝ) + θ - (r : ℝ) / 4)))
      (fun z : Fin d → ℤ => b (fun j : Fin d => (z j : ℝ) -
        aeval (Sum.elim (fun _ => (u.val : ℝ)) (fun k => (z (k.castLE j.isLt.le) : ℝ))) (P j)))
      (fun k₁ k₂ hk₁ hk₂ => by
        have h1 := phiMask_supp r hk₁
        have h2 := phiMask_supp r hk₂
        rw [abs_le] at h1 h2
        have h3 : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have h4 : |k₁ - k₂| < 1 := by exact_mod_cast h3
        have h5 := Int.abs_lt_one_iff.mp h4
        omega)
      (fun z₁ z₂ hz₁ hz₂ =>
        tri_unique_local d
          (fun i pre => aeval (Sum.elim (fun _ => (u.val : ℝ)) (fun j => (pre j : ℝ))) (P i))
          b hbsupp z₁ z₂ hz₁ hz₂)).symm
  · -- Show exp (-((q + 2) ^ 2)) ≤ 𝔼 u, F u * (g_piece r u).re
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp_le : Real.exp (-((q + 2) ^ 2)) ≤ Real.exp (-q) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc Real.exp (-((q + 2) ^ 2)) * 4
          ≤ Real.exp (-((q + 2) ^ 2)) * Real.exp 2 := mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg _)
        _ = Real.exp (-((q + 2) ^ 2) + 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-q) := Real.exp_le_exp.mpr (by nlinarith)
    exact hexp_le.trans hr
