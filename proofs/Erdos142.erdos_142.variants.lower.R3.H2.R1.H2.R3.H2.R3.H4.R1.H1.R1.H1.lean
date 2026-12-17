import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H1_R1
import Mathlib

/-!
In each fiber, two Cauchy-Schwarz estimates and character orthogonality
bound the fourth power of the spectral mass by additive energy. A fourth
moment estimate combines the fibers.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DerivativeCorrelation142

private lemma translateSum {G : Type*} [AddGroup G] [Fintype G]
    (s : G) (g : G → ℂ) : (∑ x, g (s + x)) = ∑ x, g x :=
  Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ => rfl

private lemma rotateSum {G : Type*} [Fintype G] (g : G → G → G → ℂ) :
    (∑ x, ∑ y, ∑ z, g x y z) = ∑ y, ∑ z, ∑ x, g x y z := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma innerSum {G : Type*} [Fintype G] (g : G → G → G → G → G → ℂ) :
    (∑ k, ∑ y, ∑ z, ∑ x, ∑ w, g k y z x w) =
      ∑ y, ∑ z, ∑ x, ∑ w, ∑ k, g k y z x w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact rotateSum _

private lemma castSum {G : Type*} [Fintype G] (g : G → ℝ) :
    ((∑ x, g x : ℝ) : ℂ) = ∑ x, (g x : ℂ) := by
  push_cast
  rfl

private lemma squareSum {G : Type*} [Fintype G] (g : G → ℂ) :
    ((‖∑ x, g x‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ y, g x * conj (g y) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma shiftedSquare {G : Type*} [AddGroup G] [Fintype G] (g : G → ℂ) :
    ((‖∑ x, g x‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ x, g (x + k) * conj (g x) := by
  rw [squareSum]
  calc
    _ = ∑ x, ∑ y, g y * conj (g x) := Finset.sum_comm
    _ = ∑ x, ∑ k, g (x + k) * conj (g x) :=
      Finset.sum_congr rfl fun x _ => (translateSum x (fun y => g y * conj (g x))).symm
    _ = _ := Finset.sum_comm

private lemma boundedCS {G : Type*} [Fintype G] (a b : G → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ (Fintype.card G : ℝ) * ∑ i, ‖b i‖ ^ 2 := by
  have h : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (ha i) (norm_nonneg (b i))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun _ => (1 : ℝ)) (fun i => ‖b i‖)

variable {q : ℕ} [Fact q.Prime]

private def ph (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ))

private lemma phAdd (a b : ZMod q) : ph (a + b) = ph a * ph b := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : Complex.exp c = 1 := by
    simpa [c] using Complex.exp_two_pi_mul_I
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hv : ((a + b).val : ℂ) + (q : ℂ) * (((a.val + b.val) / q : ℕ) : ℂ) =
      (a.val : ℂ) + (b.val : ℂ) := by
    rw [ZMod.val_add]
    exact_mod_cast Nat.mod_add_div (a.val + b.val) q
  change Complex.exp (c * ((a + b).val : ℂ) / q) =
    Complex.exp (c * (a.val : ℂ) / q) * Complex.exp (c * (b.val : ℂ) / q)
  rw [← Complex.exp_add]
  have he : c * (a.val : ℂ) / q + c * (b.val : ℂ) / q =
      c * ((a + b).val : ℂ) / q + (((a.val + b.val) / q : ℕ) : ℂ) * c := by
    rw [← add_div, ← mul_add, ← hv]
    field_simp [hq]
  rw [he, Complex.exp_add, Complex.exp_nat_mul, hc, one_pow, mul_one]

private lemma phNorm (a : ZMod q) : ‖ph a‖ = 1 := by
  unfold ph
  generalize a.val = n
  simp [Complex.norm_exp, Complex.div_re, Complex.mul_re, Complex.mul_im]

private lemma phPair (a b : ZMod q) : ph a * conj (ph b) = ph (a - b) := by
  have h : ph b * conj (ph b) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, phNorm]
    norm_num
  calc
    _ = (ph (a - b) * ph b) * conj (ph b) := by rw [← phAdd, sub_add_cancel]
    _ = _ := by rw [mul_assoc, h, mul_one]

private lemma phTrivial (a : ZMod q) (h : ph a = 1) : a = 0 := by
  unfold ph at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hh : (a.val : ℂ) = (n : ℂ) * (q : ℂ) := by
    apply mul_left_cancel₀ hc
    linear_combination (div_eq_iff hq).mp hn
  have hi : (a.val : ℤ) = n * (q : ℤ) := by exact_mod_cast hh
  simpa using congrArg (fun t : ℤ => (t : ZMod q)) hi

private lemma orth (a : ZMod q) :
    (∑ k : ZMod q, ph (k * a)) = if a = 0 then (q : ℂ) else 0 := by
  split_ifs with ha
  · subst a
    simp [ph, ZMod.card]
  · have hs : (∑ k : ZMod q, ph (k * a)) * ph a = ∑ k : ZMod q, ph (k * a) := by
      calc
        _ = ∑ k : ZMod q, ph ((1 + k) * a) := by
          simp only [Finset.sum_mul, add_mul, one_mul, phAdd]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = _ := translateSum 1 (fun k => ph (k * a))
    have hz : (∑ k : ZMod q, ph (k * a)) * (ph a - 1) = 0 := by
      rw [mul_sub, mul_one, hs, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (fun h => ha (phTrivial a (sub_eq_zero.mp h)))

private def wt (f : ZMod q → ℝ) (k x : ZMod q) : ℂ :=
  (f x : ℂ) * (f (x + k) : ℂ)

private lemma wtBound (f : ZMod q → ℝ) (hf : ∀ x, |f x| ≤ 1) (k x : ZMod q) :
    ‖wt f k x‖ ≤ 1 := by
  simp only [wt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa using mul_le_mul (hf x) (hf (x + k)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

private def ker (ξ : ZMod q → ZMod q) (k x y : ZMod q) : ℂ :=
  ph (k * ξ (y - x))

private def row (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (k x : ZMod q) : ℂ :=
  ∑ y, wt f k y * ker ξ k x y

private def diffPhase (ξ : ZMod q → ZMod q) (k y z x : ZMod q) : ℂ :=
  ph (k * (ξ (y - x) - ξ (z - x)))

private def col (ξ : ZMod q → ZMod q) (k y z : ZMod q) : ℂ :=
  ∑ x, diffPhase ξ k y z x

private def mass (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) : ℝ :=
  ∑ h : ZMod q, ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) * ph (x * ξ h)‖ ^ 2

private lemma massId (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) :
    (mass f ξ : ℂ) = ∑ p : ZMod q × ZMod q, wt f p.1 p.2 * row f ξ p.1 p.2 := by
  let g (h x : ZMod q) : ℂ := ((f x * f (x + h) : ℝ) : ℂ) * ph (x * ξ h)
  have hg (h k x : ZMod q) : g h (x + k) * conj (g h x) =
      wt f k x * (wt f k (x + h) * ph (k * ξ h)) := by
    simp only [g, wt, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    rw [show x + k + h = x + h + k by abel]
    have hp := phPair ((x + k) * ξ h) (x * ξ h)
    rw [show (x + k) * ξ h - x * ξ h = k * ξ h by ring] at hp
    rw [← hp]
    ring
  change ((∑ h, ‖∑ x, g h x‖ ^ 2 : ℝ) : ℂ) = _
  calc
    _ = ∑ h, ∑ k, ∑ x, wt f k x * (wt f k (x + h) * ph (k * ξ h)) := by
      rw [castSum]
      simp_rw [shiftedSquare, hg]
    _ = ∑ k, ∑ x, ∑ h, wt f k x * (wt f k (x + h) * ph (k * ξ h)) :=
      rotateSum _
    _ = _ := by
      simp only [Fintype.sum_prod_type, row, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
      simpa [ker] using translateSum x (fun y => wt f k x * (wt f k y * ker ξ k x y))

private def secondMass (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) : ℝ :=
  ∑ p : ZMod q × ZMod q, ‖row f ξ p.1 p.2‖ ^ 2

private lemma secondId (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) :
    (secondMass f ξ : ℂ) = ∑ p : ZMod q × ZMod q × ZMod q,
      (wt f p.1 p.2.1 * wt f p.1 p.2.2) * col ξ p.1 p.2.1 p.2.2 := by
  rw [secondMass, castSum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp (x y z : ZMod q) : ker ξ k x y * conj (ker ξ k x z) = diffPhase ξ k y z x := by
    unfold ker diffPhase
    rw [mul_sub]
    exact phPair _ _
  have hg (x y z : ZMod q) :
      wt f k y * ker ξ k x y * conj (wt f k z * ker ξ k x z) =
        (wt f k y * wt f k z) * diffPhase ξ k y z x := by
    rw [← hp, map_mul]
    simp only [wt, map_mul, Complex.conj_ofReal]
    ring
  calc
    _ = ∑ x, ∑ y, ∑ z, (wt f k y * wt f k z) * diffPhase ξ k y z x := by
      simp only [row, squareSum, hg]
    _ = ∑ y, ∑ z, ∑ x, (wt f k y * wt f k z) * diffPhase ξ k y z x :=
      rotateSum _
    _ = _ := by simp only [col, Finset.mul_sum]

private def energy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ξ : G → G) : ℕ :=
  ((Finset.univ : Finset (G × G × G × G)).filter fun t =>
    t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧
      ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2).card

private lemma countDiff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ξ : G → G) (v : ℂ) :
    (∑ y, ∑ z, ∑ x, ∑ w, if ξ (y - x) - ξ (z - x) - (ξ (y - w) - ξ (z - w)) = 0
      then v else 0) = (Fintype.card G : ℂ) * v * (energy ξ : ℂ) := by
  classical
  let D (a b c : G) : ℂ := if ξ a + ξ b = ξ c + ξ (a + b - c) then 1 else 0
  let P (t : G × G × G × G) : Prop :=
    t.1 + t.2.1 = t.2.2.1 + t.2.2.2 ∧ ξ t.1 + ξ t.2.1 = ξ t.2.2.1 + ξ t.2.2.2
  have hcard : (energy ξ : ℂ) = ∑ a, ∑ b, ∑ c, D a b c := by
    calc
      _ = ∑ t : G × G × G × G, if P t then (1 : ℂ) else 0 := by
        simp [energy, P, ← Finset.sum_filter]
      _ = _ := by
        simp only [Fintype.sum_prod_type, P]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        have he (d : G) : (a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d) ↔
            d = a + b - c ∧ ξ a + ξ b = ξ c + ξ (a + b - c) := by
          constructor
          · rintro ⟨hs, ht⟩
            have hd : d = a + b - c := by rw [hs]; abel
            exact ⟨hd, hd ▸ ht⟩
          · rintro ⟨rfl, ht⟩
            exact ⟨by abel, ht⟩
        simp_rw [he]
        by_cases hh : ξ a + ξ b = ξ c + ξ (a + b - c) <;> simp [D, hh]
  let J (t : G × G × G × G) : ℂ :=
    if ξ (t.1 - t.2.2.1) - ξ (t.2.1 - t.2.2.1) -
      (ξ (t.1 - t.2.2.2) - ξ (t.2.1 - t.2.2.2)) = 0 then v else 0
  let e : (G × G × G × G) ≃ (G × G × G × G) :=
    { toFun := fun ⟨s, a, b, c⟩ => (s + a, s + c, s, s + c - b)
      invFun := fun ⟨y, z, x, w⟩ => (x, y - x, z - w, z - x)
      left_inv := by
        rintro ⟨s, a, b, c⟩
        change (s, s + a - s, s + c - (s + c - b), s + c - s) = (s, a, b, c)
        simp only [Prod.mk.injEq]
        repeat' constructor
        all_goals abel
      right_inv := by
        rintro ⟨y, z, x, w⟩
        change (x + (y - x), x + (z - x), x, x + (z - x) - (z - w)) = (y, z, x, w)
        simp only [Prod.mk.injEq]
        repeat' constructor
        all_goals abel }
  have hj (p : G × G × G × G) : J (e p) = v * D p.2.1 p.2.2.1 p.2.2.2 := by
    rcases p with ⟨s, a, b, c⟩
    change (if ξ (s + a - s) - ξ (s + c - s) -
        (ξ (s + a - (s + c - b)) - ξ (s + c - (s + c - b))) = 0 then v else 0) =
      v * D a b c
    rw [show s + a - s = a by abel, show s + c - s = c by abel,
      show s + a - (s + c - b) = a + b - c by abel,
      show s + c - (s + c - b) = b by abel,
      show ξ a - ξ c - (ξ (a + b - c) - ξ b) = (ξ a + ξ b) - (ξ c + ξ (a + b - c)) by abel]
    by_cases hh : ξ a + ξ b = ξ c + ξ (a + b - c) <;> simp [sub_eq_zero, D, hh]
  calc
    _ = ∑ p : G × G × G × G, J p := by simp only [Fintype.sum_prod_type, J]
    _ = ∑ p : G × G × G × G, v * D p.2.1 p.2.2.1 p.2.2.2 :=
      (Fintype.sum_equiv e _ _ fun p => (hj p).symm).symm
    _ = _ := by
      simp [Fintype.sum_prod_type, ← Finset.mul_sum, hcard, nsmul_eq_mul]
      ring

private lemma colCount (ξ : ZMod q → ZMod q) :
    (∑ p : ZMod q × ZMod q × ZMod q, ‖col ξ p.1 p.2.1 p.2.2‖ ^ 2) =
      (q : ℝ) ^ 2 * (energy ξ : ℝ) := by
  apply Complex.ofReal_injective
  rw [castSum]
  have hp (k y z x w : ZMod q) :
      diffPhase ξ k y z x * conj (diffPhase ξ k y z w) =
        ph (k * (ξ (y - x) - ξ (z - x) - (ξ (y - w) - ξ (z - w)))) := by
    unfold diffPhase
    rw [mul_sub k (ξ (y - x) - ξ (z - x))]
    exact phPair _ _
  simp only [Fintype.sum_prod_type, col, squareSum, hp]
  rw [innerSum]
  simp_rw [orth]
  rw [countDiff, ZMod.card]
  push_cast
  ring

private lemma massBound (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (hf : ∀ x, |f x| ≤ 1) :
    mass f ξ ^ 4 ≤ (q : ℝ) ^ 9 * (energy ξ : ℝ) := by
  have hs : mass f ξ ^ 2 ≤ (q : ℝ) ^ 2 * secondMass f ξ := by
    have hh := boundedCS (fun p : ZMod q × ZMod q => wt f p.1 p.2)
      (fun p => row f ξ p.1 p.2) (fun p => wtBound f hf p.1 p.2)
    rw [← massId] at hh
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Fintype.card_prod,
      ZMod.card, Nat.cast_mul] at hh
    simpa only [secondMass, pow_two] using hh
  have ht : secondMass f ξ ^ 2 ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 2 * (energy ξ : ℝ)) := by
    have hw (p : ZMod q × ZMod q × ZMod q) : ‖wt f p.1 p.2.1 * wt f p.1 p.2.2‖ ≤ 1 := by
      rw [norm_mul]
      simpa using mul_le_mul (wtBound f hf p.1 p.2.1) (wtBound f hf p.1 p.2.2)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hh := boundedCS (fun p : ZMod q × ZMod q × ZMod q => wt f p.1 p.2.1 * wt f p.1 p.2.2)
      (fun p => col ξ p.1 p.2.1 p.2.2) hw
    rw [← secondId, colCount] at hh
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Fintype.card_prod,
      ZMod.card, Nat.cast_mul] at hh
    convert hh using 1
    ring
  have h1 := pow_le_pow_left₀ (sq_nonneg (mass f ξ)) hs 2
  have h2 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (q : ℝ) ^ 4)
  nlinarith only [h1, h2]

private lemma sumFourth (t : ZMod q → ℝ) :
    (∑ i, t i) ^ 4 ≤ (q : ℝ) ^ 3 * ∑ i, t i ^ 4 := by
  have cs (u : ZMod q → ℝ) : (∑ i, u i) ^ 2 ≤ (q : ℝ) * ∑ i, u i ^ 2 := by
    simpa [ZMod.card] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q))
      (fun _ => (1 : ℝ)) u
  have hpow (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have hb : (∑ i, t i ^ 2) ^ 2 ≤ (q : ℝ) * ∑ i, t i ^ 4 := by
    calc
      _ ≤ (q : ℝ) * ∑ i, (t i ^ 2) ^ 2 := cs (fun i => t i ^ 2)
      _ = _ := by
        apply congrArg (fun z : ℝ => (q : ℝ) * z)
        exact Finset.sum_congr rfl fun i _ => hpow (t i)
  calc
    _ = ((∑ i, t i) ^ 2) ^ 2 := by ring
    _ ≤ ((q : ℝ) * ∑ i, t i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cs t) 2
    _ = (q : ℝ) ^ 2 * (∑ i, t i ^ 2) ^ 2 := by ring
    _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) * ∑ i, t i ^ 4) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by ring

end DerivativeCorrelation142

open DerivativeCorrelation142

theorem Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H2.R3.H4.R1.H1.R1.H1 :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H1_R1.H1 := by
  intro q inst f ξ δ hδ hf hm
  let g (i x : ZMod q) : ℝ := f x * f (x + i)
  let M (i : ZMod q) : ℝ := mass (g i) (ξ i)
  have hg (i x : ZMod q) : |g i x| ≤ 1 := by
    change |f x * f (x + i)| ≤ 1
    rw [abs_mul]
    simpa using mul_le_mul (hf x) (hf (x + i)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hp (i j x : ZMod q) :
      g i x * g i (x + j) = f x * f (x + i) * f (x + j) * f (x + i + j) := by
    dsimp only [g]
    rw [add_right_comm x j i]
    ring
  have hM : (q : ℝ) ^ 4 * δ ≤ ∑ i, M i := by
    simpa only [M, mass, hp, ph] using hm
  have hfour := (pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℝ) ^ 4 * δ) hM 4).trans
    (sumFourth M)
  have hb : (∑ i, M i ^ 4) ≤ (q : ℝ) ^ 9 * ∑ i, (energy (ξ i) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => massBound (g i) (ξ i) (hg i)
  have htotal := hfour.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  change δ ^ 4 * (q : ℝ) ^ 4 ≤ ∑ i, (energy (ξ i) : ℝ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  by_contra! hn
  have hc := mul_pos (pow_pos hq 12) (sub_pos.mpr hn)
  nlinarith only [htotal, hc]

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R1_H1_R1.H1 :=
  Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H2.R3.H4.R1.H1.R1.H1

end
