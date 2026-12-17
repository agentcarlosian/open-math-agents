import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1
import Mathlib

/-! Split the cube average into derivative averages and count popular triples
for the bounded real tests supplied by the lower-degree hypothesis. -/

namespace LowerCubeStep

open Real
open scoped BigOperators

variable {G : Type} [AddCommGroup G]

private noncomputable def cubeMass [Fintype G] (D : ℕ) (f : G → ℂ) : ℂ :=
  𝔼 h : Fin D → G, 𝔼 x, ∏ v : Fin D → Bool,
    (let z := f (x + ∑ i, if v i then h i else 0)
     if (∑ i, if v i then 1 else 0 : ℕ) % 2 = 0 then z else star z)

private lemma cube_term_norm [Fintype G] (D : ℕ) (f : G → ℂ) (h : Fin D → G)
    (x : G) (v : Fin D → Bool) :
    ‖(let z := f (x + ∑ i, if v i then h i else 0)
      if (∑ i, if v i then 1 else 0 : ℕ) % 2 = 0 then z else star z)‖ =
    ‖f (x + ∑ i, if v i then h i else 0)‖ := by
  dsimp only
  split_ifs
  · rfl
  · exact norm_star _

private lemma norm_cubeMass_le_one [Fintype G] [Nonempty G] (D : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : ‖cubeMass D f‖ ≤ 1 := by
  unfold cubeMass
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro v _
    exact norm_nonneg _
  · intro v _
    rw [cube_term_norm]
    exact hf _

private lemma cube_pair (f : G → ℂ) (t y : G) (a : ℕ) :
    (if (1 + a) % 2 = 0 then f (y + t) else star (f (y + t))) *
      (if a % 2 = 0 then f y else star (f y)) =
    (if a % 2 = 0 then f y * star (f (y + t)) else star (f y * star (f (y + t)))) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have h1 : (1 + a) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_pos h, if_pos h]
    ring
  · have h1 : (1 + a) % 2 = 0 := by omega
    have h0 : a % 2 ≠ 0 := by omega
    rw [if_pos h1, if_neg h0, if_neg h0, star_mul', star_star]
    ring

private lemma cubeMass_succ [Fintype G] (D : ℕ) (f : G → ℂ) :
    cubeMass (D + 1) f = 𝔼 t : G, cubeMass D (fun x => f x * star (f (x + t))) := by
  unfold cubeMass
  rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (D + 1) => G)).symm
    (fun h : Fin (D + 1) → G => 𝔼 x, ∏ v : Fin (D + 1) → Bool,
      (let z := f (x+∑ i, if v i then h i else 0)
       if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z))
    (fun q : G × (Fin D → G) => 𝔼 x, ∏ v : Fin D → Bool,
      (let z := (fun x => f x * star (f (x + q.1))) (x+∑ i, if v i then q.2 i else 0)
       if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z))]
  · rw [← Finset.univ_product_univ, Finset.expect_product]
  · intro h
    apply Finset.expect_congr rfl
    intro x _
    rw [Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (D + 1) => Bool)).symm
      (fun v : Fin (D + 1) → Bool =>
        (let z := f (x+∑ i, if v i then h i else 0)
         if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z))
      (fun w : Bool × (Fin D → Bool) =>
        (if ((if w.1 then 1 else 0) + ∑ i, if w.2 i then 1 else 0 : ℕ)%2=0
          then f (x + ((if w.1 then h 0 else 0) + ∑ i : Fin D, if w.2 i then h i.succ else 0))
          else star (f (x + ((if w.1 then h 0 else 0) + ∑ i : Fin D, if w.2 i then h i.succ else 0)))))]
    · rw [Fintype.prod_prod_type, Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro v _
      rw [Fintype.prod_bool]
      simp only [if_true, Bool.false_eq_true, if_false, zero_add, Fin.consEquiv_symm_apply]
      have := cube_pair f (h 0) (x + ∑ i : Fin D, if v i then h i.succ else 0)
        (∑ i : Fin D, if v i then 1 else 0)
      simp only [add_assoc] at this ⊢
      rw [add_comm (h 0) (∑ i : Fin D, if v i then h i.succ else 0)]
      exact this
    · intro v
      simp only [Fin.consEquiv_symm_apply, Fin.sum_univ_succ]
      rfl

private lemma many_derivatives [Fintype G] [Nonempty G] (D : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η) (hmass : η ≤ (cubeMass (D + 1) f).re) :
    ∃ H : Finset G, η / 2 * (Fintype.card G : ℝ) ≤ (H.card : ℝ) ∧
      ∀ t ∈ H, η / 2 ≤ (cubeMass D (fun x => f x * star (f (x + t)))).re := by
  classical
  let r : G → ℝ := fun t => (cubeMass D (fun x => f x * star (f (x + t)))).re
  have hr1 : ∀ t, r t ≤ 1 := by
    intro t
    apply (Complex.re_le_norm _).trans
    apply norm_cubeMass_le_one
    intro x
    rw [norm_mul, norm_star]
    exact mul_le_one₀ (hf x) (norm_nonneg _) (hf _)
  have hsum : (Fintype.card G : ℝ) * (cubeMass (D + 1) f).re = ∑ t, r t := by
    rw [cubeMass_succ]
    have h := Finset.card_smul_expect (Finset.univ : Finset G)
      (fun t => cubeMass D (fun x => f x * star (f (x + t))))
    rw [Finset.card_univ, nsmul_eq_mul] at h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    rw [← h2]
    simp
  let H : Finset G := Finset.univ.filter (fun t => η / 2 ≤ r t)
  refine ⟨H, ?_, fun t ht => (Finset.mem_filter.mp ht).2⟩
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) (fun t => η / 2 ≤ r t) r
  have h1 : ∑ t ∈ H, r t ≤ (H.card : ℝ) := by
    calc ∑ t ∈ H, r t ≤ ∑ _t ∈ H, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hr1 t)
         _ = _ := by simp
  have h2 : ∑ t ∈ Finset.univ.filter (fun t => ¬ η / 2 ≤ r t), r t ≤
      (Fintype.card G : ℝ) * (η / 2) := by
    calc ∑ t ∈ Finset.univ.filter (fun t => ¬ η / 2 ≤ r t), r t
        ≤ ∑ _t ∈ Finset.univ.filter (fun t => ¬ η / 2 ≤ r t), (η / 2) :=
          Finset.sum_le_sum (fun t ht => (not_le.mp (Finset.mem_filter.mp ht).2).le)
      _ = ((Finset.univ.filter (fun t => ¬ η / 2 ≤ r t)).card : ℝ) * (η / 2) := by simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact_mod_cast Finset.card_le_univ _
  have h3 : (Fintype.card G : ℝ) * η ≤ ∑ t, r t := by
    rw [← hsum]
    exact mul_le_mul_of_nonneg_left hmass hN.le
  have h4 : ∑ t, r t ≤ (H.card : ℝ) + (Fintype.card G : ℝ) * (η / 2) := by
    rw [← hsplit]
    exact add_le_add h1 h2
  linarith

end LowerCubeStep

namespace LowerTestStep

open Finset
open scoped BigOperators

variable {G : Type*} [Fintype G] [AddCommGroup G]

private lemma mean_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) f

private lemma reverse_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, f a b c) = 𝔼 c, 𝔼 b, 𝔼 a, f a b c := by
  calc
    _ = 𝔼 a, 𝔼 c, 𝔼 b, f a b c :=
      expect_congr rfl fun a _ => expect_comm _ _ _
    _ = 𝔼 c, 𝔼 a, 𝔼 b, f a b c := expect_comm _ _ _
    _ = _ := expect_congr rfl fun c _ => expect_comm _ _ _

private lemma fourth_power_le (W : G → G → ℝ) :
    (𝔼 a, 𝔼 x, W a x)^4 ≤
      𝔼 s, 𝔼 a, 𝔼 b, 𝔼 x, W a x * W (a-s) (x+s) * (W b x * W (b-s) (x+s)) := by
  let F (u x : G) := W (u-x) x
  let D (s x : G) := 𝔼 a, W a x * W (a-s) (x+s)
  have hmean : (𝔼 u, 𝔼 x, F u x) = 𝔼 a, 𝔼 x, W a x := by
    calc
      _ = 𝔼 x, 𝔼 u, F u x := expect_comm _ _ _
      _ = 𝔼 x, 𝔼 a, W a x := expect_congr rfl fun x _ =>
        Fintype.expect_equiv (Equiv.subRight x) _ _ fun _ => rfl
      _ = _ := expect_comm _ _ _
  have hD (s x : G) : D s x = 𝔼 u, F u x * F u (x+s) := by
    symm
    apply Fintype.expect_equiv (Equiv.subRight x)
    intro u
    simp only [F, Equiv.subRight_apply, sub_sub]
  have henergy : (𝔼 s, 𝔼 x, D s x) = 𝔼 u, (𝔼 x, F u x)^2 := by
    simp_rw [hD]
    rw [reverse_three]
    apply expect_congr rfl
    intro u _
    rw [sq, Fintype.expect_mul_expect]
    refine expect_congr rfl fun x _ => ?_
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  have first : (𝔼 a, 𝔼 x, W a x)^2 ≤ 𝔼 s, 𝔼 x, D s x := by
    rw [← hmean, henergy]
    exact mean_sq _
  have second : (𝔼 s, 𝔼 x, D s x)^2 ≤ 𝔼 s, 𝔼 x, (D s x)^2 :=
    (mean_sq _).trans (expect_le_expect fun s _ => mean_sq _)
  calc
    _ = ((𝔼 a, 𝔼 x, W a x)^2)^2 := by ring
    _ ≤ (𝔼 s, 𝔼 x, D s x)^2 := pow_le_pow_left₀ (sq_nonneg _) first 2
    _ ≤ _ := second
    _ = 𝔼 s, 𝔼 a, 𝔼 b, 𝔼 x, W a x * W (a-s) (x+s) * (W b x * W (b-s) (x+s)) := by
      refine expect_congr rfl fun s _ => ?_
      simp only [D, sq, Fintype.expect_mul_expect]
      calc
        _ = 𝔼 a, 𝔼 x, 𝔼 b, W a x * W (a-s) (x+s) * (W b x * W (b-s) (x+s)) :=
          expect_comm _ _ _
        _ = _ := expect_congr rfl fun a _ => expect_comm _ _ _

private lemma many_large {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ)
    (hu : ∀ i, f i ≤ 1) {t : ℝ} (ht : 0 ≤ t) (h : 2*t ≤ 𝔼 i, f i) :
    ∃ T : Finset I, t * Fintype.card I ≤ T.card ∧ ∀ i ∈ T, t ≤ f i := by
  classical
  let T := univ.filter fun i => t ≤ f i
  have hbound : (𝔼 i, f i) ≤ 𝔼 i, (t + if i ∈ T then (1 : ℝ) else 0) := by
    apply expect_le_expect
    intro i _
    by_cases hi : i ∈ T
    · simp only [hi, if_true]
      linarith [hu i]
    · simp only [hi, if_false, add_zero]
      exact le_of_not_ge (by simpa [T] using hi)
  have hind : (𝔼 i : I, if i ∈ T then (1 : ℝ) else 0) =
      (T.card : ℝ) / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  rw [expect_add_distrib, Fintype.expect_const, hind] at hbound
  refine ⟨T, (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card I : ℝ))).mp
    (by linarith), ?_⟩
  intro i hi
  simpa [T] using hi

private lemma mean_pair {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 z, f z) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset I) (univ : Finset J) f

private lemma popular_triples (H : Finset G) (W : G → G → ℝ)
    (hw : ∀ h x, W h x ∈ Set.Icc 0 1)
    (hz : ∀ h ∉ H, ∀ x, W h x = 0) {δ : ℝ} (hδ : 0 < δ) (hm : δ ≤ 𝔼 h, 𝔼 x, W h x) :
    ∃ T : Finset (G × G × G), δ^4/2 * (Fintype.card G : ℝ)^3 ≤ T.card ∧
      ∀ z ∈ T, z.2.1 ∈ H ∧ z.2.1-z.1 ∈ H ∧ z.2.2 ∈ H ∧ z.2.2-z.1 ∈ H ∧
        δ^4/2 ≤ 𝔼 x, W z.2.1 x * W (z.2.1-z.1) (x+z.1) *
          (W z.2.2 x * W (z.2.2-z.1) (x+z.1)) := by
  classical
  let C (z : G × G × G) := 𝔼 x, W z.2.1 x * W (z.2.1-z.1) (x+z.1) *
      (W z.2.2 x * W (z.2.2-z.1) (x+z.1))
  have hf : δ^4 ≤ 𝔼 z, C z := by
    rw [mean_pair]
    simp_rw [mean_pair (fun z : G × G => C (_,z))]
    exact (pow_le_pow_left₀ hδ.le hm _).trans (fourth_power_le W)
  have hu (z) : C z ≤ 1 := by
    apply expect_le univ_nonempty
    intro x _
    have hp (a b y z : G) : W a y * W b z ≤ 1 :=
      mul_le_one₀ (hw _ _).2 (hw _ _).1 (hw _ _).2
    exact mul_le_one₀ (hp ..) (mul_nonneg (hw _ _).1 (hw _ _).1) (hp ..)
  obtain ⟨T, hT, hgood⟩ := many_large C hu (t := δ^4/2) (by positivity) (by linarith)
  refine ⟨T, ?_, ?_⟩
  · simpa [Fintype.card_prod, pow_succ, mul_assoc] using hT
  · intro z hzT
    have hg := hgood z hzT
    have hc : 0 < C z := lt_of_lt_of_le (by positivity : 0 < δ^4/2) hg
    refine ⟨?_, ?_, ?_, ?_, hg⟩ <;> by_contra h <;> simp [C, hz _ h] at hc

private lemma derivative_tests (f : G → ℂ) (H : Finset G) (g : G → G → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ h ∈ H, ∀ x, g h x ∈ Set.Icc 0 1)
    (hH : ε * Fintype.card G ≤ H.card)
    (hc : ∀ h ∈ H, ε ≤ ‖𝔼 x, f x * star (f (x+h)) * (g h x : ℂ)‖) :
    ∃ T : Finset (G × G × G), ε^8/2 * (Fintype.card G : ℝ)^3 ≤ T.card ∧
      ∀ z ∈ T, z.2.1 ∈ H ∧ z.2.1-z.1 ∈ H ∧ z.2.2 ∈ H ∧ z.2.2-z.1 ∈ H ∧
        ε^8/2 ≤ ‖𝔼 x, star (g z.2.1 x : ℂ) * (g (z.2.1-z.1) (x+z.1) : ℂ) *
          (g z.2.2 x : ℂ) * star (g (z.2.2-z.1) (x+z.1) : ℂ)‖ := by
  classical
  let W (h x : G) : ℝ := if h ∈ H then g h x else 0
  have hw : ∀ h x, W h x ∈ Set.Icc 0 1 := by
    intro h x
    by_cases hh : h ∈ H
    · simpa only [W, if_pos hh] using hg h hh x
    · simp [W, hh]
  have hm (h) (hh : h ∈ H) : ε ≤ 𝔼 x, W h x := by
    apply (hc h hh).trans
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    refine expect_le_expect fun x _ => ?_
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg h hh x).1,
      W, if_pos hh]
    calc
      _ ≤ 1 * g h x := mul_le_mul_of_nonneg_right
        (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (hg h hh x).1
      _ = _ := one_mul _
  have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmean : ε^2 ≤ 𝔼 h, 𝔼 x, W h x := by
    have h₁ : ε ≤ (H.card : ℝ) / Fintype.card G := (le_div_iff₀ hcard).mpr hH
    calc
      _ ≤ ε * ((H.card : ℝ) / Fintype.card G) := by rw [sq]; gcongr
      _ = 𝔼 h : G, if h ∈ H then ε else 0 := by
        have hind : (𝔼 h : G, if h ∈ H then (1 : ℝ) else 0) =
            (H.card : ℝ) / Fintype.card G := by rw [Fintype.expect_eq_sum_div_card]; simp
        rw [← hind, Finset.mul_expect]
        refine expect_congr rfl fun h _ => ?_
        split_ifs <;> simp
      _ ≤ _ := by
        refine expect_le_expect fun h _ => ?_
        by_cases hh : h ∈ H
        · simpa only [if_pos hh] using hm h hh
        · simp [W, hh]
  obtain ⟨T, ht, hgood⟩ := popular_triples H W hw (fun h hh x => by simp [W, hh]) (sq_pos_of_pos hε) hmean
  have he : (ε^2)^4 = ε^8 := by ring
  rw [he] at ht hgood
  refine ⟨T, ht, ?_⟩
  intro z hz
  obtain ⟨ha, hb, hc, hd, hz'⟩ := hgood z hz
  refine ⟨ha, hb, hc, hd, ?_⟩
  simp only [W, if_pos ha, if_pos hb, if_pos hc, if_pos hd] at hz'
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_expect,
    Complex.norm_real, Real.norm_eq_abs]
  apply le_trans ?_ (le_abs_self _)
  simpa only [mul_assoc] using hz'

private lemma reverse_norm (f : G → ℂ) (h : G) (v : G → ℝ) :
    ‖𝔼 x, f (x+h) * star (f x) * (v x : ℂ)‖ =
    ‖𝔼 x, f x * star (f (x+h)) * (v x : ℂ)‖ := by
  have hconj : star (𝔼 x, f x * star (f (x+h)) * (v x : ℂ)) =
      𝔼 x, f (x+h) * star (f x) * (v x : ℂ) := by
    simp [Fintype.expect_eq_sum_div_card, Complex.star_def, mul_comm, mul_left_comm, mul_assoc]
  rw [← hconj, norm_star]

private lemma periodized_bump_mem {d : ℕ}
    (center : (i : Fin d) → (Fin i.val → ℤ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ y, φ y ∈ Set.Icc 0 1)
    (hs : ∀ y, φ y ≠ 0 → ∀ i, |y i| ≤ 1/4) :
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) -
      center i (fun j => z (j.castLE i.isLt.le)))) ∈ Set.Icc 0 1 := by
  classical
  let arg (z : Fin d → ℤ) (i : Fin d) :=
    (z i : ℝ) - center i (fun j => z (j.castLE i.isLt.le))
  change (∑' z, φ (arg z)) ∈ Set.Icc 0 1
  by_cases hall : ∀ z, φ (arg z) = 0
  · simp [hall]
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  have unique (w : Fin d → ℤ) (hw : φ (arg w) ≠ 0) : z = w := by
    have step : ∀ n : ℕ, ∀ i : Fin d, i.val = n → z i = w i := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i hi
        have prev : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
            fun j : Fin i.val => w (j.castLE i.isLt.le) := by
          funext j
          exact ih j.val (hi ▸ j.isLt) _ rfl
        have hu := abs_le.mp (hs _ hz i)
        have hv := abs_le.mp (hs _ hw i)
        dsimp only [arg] at hu hv
        rw [prev] at hu
        have h₁ : (z i : ℝ) < w i + 1 := by linarith
        have h₂ : (w i : ℝ) < z i + 1 := by linarith
        have hi₁ : z i < w i + 1 := by exact_mod_cast h₁
        have hi₂ : w i < z i + 1 := by exact_mod_cast h₂
        omega
    exact funext fun i => step i i rfl
  rw [tsum_eq_single z (fun w hw => by
    by_contra h
    exact hw (unique w h).symm)]
  exact hφ _

end LowerTestStep

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

private def derivativeChart (r : ℕ) (n : ℕ+) (y : ℝ) (g : ZMod n → ℂ) : Prop :=
  ∃ (l : ℕ) (w : Fin l → ℕ) (P : (i : Fin l) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin l → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 r) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
      (Sum.elim 1 fun j => w (j.castLE i.isLt.le)) m ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧
    LipschitzWith L b ∧ l + log (2+L) ≤ y ∧
    ∀ u, g u = ((∑' z : Fin l → ℤ, b fun i => (z i : ℝ) -
      aeval (Sum.elim (fun _ => (ZMod.val u : ℝ)) fun j =>
        (z (j.castLE i.isLt.le) : ℝ)) (P i)) : ℝ)

private lemma enlarged_budget (p : ℝ) (k : ℕ) (hp : 2 ≤ p) :
    (p+k)^k ≤ (p + (k+4 : ℕ))^(k+4) ∧
    exp (-(p + (k+4 : ℕ))^(k+4)) ≤ (exp (-(p+k)^k))^8 / 2 := by
  let b : ℝ := p + (k+4 : ℕ)
  have hb : 2 ≤ b := by dsimp [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpk : 1 ≤ p + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hY : 1 ≤ (p+k)^k := one_le_pow₀ hpk
  have hmb : (p+k)^k ≤ b^k := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [b]
    push_cast
    linarith
  have h16 : (16:ℝ) ≤ b^4 := by
    calc (16:ℝ) = (2:ℝ)^4 := by norm_num
         _ ≤ b^4 := pow_le_pow_left₀ (by norm_num) hb _
  have hscale : 16*(p+k)^k ≤ b^(k+4) := by
    rw [pow_add]
    calc
      _ = (p+k)^k * 16 := mul_comm _ _
      _ ≤ b^k * b^4 := mul_le_mul hmb h16 (by norm_num) (by positivity)
  change (p+k)^k ≤ b^(k+4) ∧ exp (-(b^(k+4))) ≤ (exp (-((p+k)^k)))^8 / 2
  refine ⟨by linarith, (le_div_iff₀ (by norm_num)).mpr ?_⟩
  calc
    _ ≤ exp (-(b^(k+4))) * exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1:ℝ)]) (exp_pos _).le
    _ = exp (-(b^(k+4))+1) := (exp_add _ _).symm
    _ ≤ exp ((8:ℕ) * (-((p+k)^k))) := by apply exp_le_exp.mpr; norm_num; linarith
    _ = _ := exp_nat_mul _ _

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1.H1
  dsimp only
  rintro d ⟨k₀, hk₀, hyp⟩
  let D := d + 4
  let m : ℕ := 2^D
  let N : ℕ := 2^(D+1)
  have hN : N = m * 2 := pow_succ 2 D
  have hNm : (N : ℝ) = (m : ℝ) * 2 := by exact_mod_cast hN
  have hm₁ : (1 : ℝ) ≤ m := by
    have hpos : 0 < m := by dsimp only [m]; positivity
    exact_mod_cast (show 1 ≤ m from hpos)
  let k : ℕ := 2*k₀+N+16
  refine ⟨k+4, by omega, ?_⟩
  intro n p hp f hf _ mass
  let B : ℝ := p + k
  let y : ℝ := B^k
  let Y : ℝ := (p+(k+4 : ℕ))^(k+4)
  obtain ⟨hy, hcut⟩ := enlarged_budget p k hp
  change y ≤ Y at hy
  change exp (-Y) ≤ (exp (-y))^8 / 2 at hcut
  have hmono : exp (-Y) ≤ exp (-y) := exp_le_exp.mpr (neg_le_neg hy)
  have hk₀r : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hNr : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hB : B = p + 2*(k₀:ℝ) + (N:ℝ) + 16 := by
    dsimp only [B,k]
    push_cast
    ring
  have hB16 : 16 ≤ B := by linarith only [hB, hp, hk₀r, hNr]
  have hB1 : 1 ≤ B := by linarith only [hB16]
  have hBsq : 16*B ≤ B^2 := by
    nlinarith only [mul_nonneg (by linarith only [hB1] : 0 ≤ B)
      (by linarith only [hB16] : 0 ≤ B-16)]
  have hy₀ : (2*p+1+k₀)^k₀ ≤ y := by
    calc (2*p+1+k₀)^k₀ ≤ (B^2)^k₀ :=
           pow_le_pow_left₀ (by linarith only [hp, hk₀r])
             (by linarith only [hBsq, hB, hp, hk₀r, hNr]) _
         _ = B^(2*k₀) := (pow_mul _ _ _).symm
         _ ≤ B^k := pow_le_pow_right₀ hB1 (by dsimp only [k]; omega)
  have hy₁ : (N:ℝ)*p+1 ≤ y := by
    calc (N:ℝ)*p+1 ≤ ((N:ℝ)+1)*p := by linarith only [hp]
         _ ≤ B^2 := by
           rw [sq]
           exact mul_le_mul (by linarith only [hB, hp, hk₀r])
             (by linarith only [hB, hk₀r, hNr]) (by linarith only [hp])
             (by linarith only [hB1])
         _ ≤ B^k := pow_le_pow_right₀ hB1 (by dsimp only [k]; omega)
  have hhalf : exp (-1 : ℝ) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [add_one_le_exp (1 : ℝ)]
  have hη : exp (-p)^N = exp (-((N:ℝ)*p)) := by
    rw [← exp_nat_mul]
    congr 1
    ring
  have hshift : exp (-y) ≤ exp (-p)^N / 2 := by
    rw [hη]
    calc exp (-y) ≤ exp (-((N:ℝ)*p) + -1) := exp_le_exp.mpr (by linarith only [hy₁])
         _ = exp (-((N:ℝ)*p)) * exp (-1) := exp_add _ _
         _ ≤ _ := by
           simpa only [div_eq_mul_inv, one_mul] using
             mul_le_mul_of_nonneg_left hhalf (exp_pos (-((N:ℝ)*p))).le
  have hsmall : exp (-(2*p+1))^m ≤ exp (-p)^N / 2 := by
    have he : exp (-(2*p+1))^m = exp (-((N:ℝ)*p) + -(m:ℝ)) := by
      rw [← exp_nat_mul, hNm]
      congr 1
      ring
    rw [he, hη, exp_add]
    have hmhalf : exp (-(m:ℝ)) ≤ 1/2 :=
      (exp_le_exp.mpr (neg_le_neg hm₁)).trans hhalf
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hmhalf (exp_pos (-((N:ℝ)*p))).le
  obtain ⟨H, hH₀, hmass⟩ := LowerCubeStep.many_derivatives D f hf
    (by positivity : 0 ≤ exp (-p)^N) mass
  rw [ZMod.card] at hH₀
  have hH : exp (-y) * ((n : ℕ) : ℝ) ≤ H.card :=
    (mul_le_mul_of_nonneg_right hshift (Nat.cast_nonneg _)).trans hH₀
  have existsTest (h : ZMod n) : ∃ g : ZMod n → ℂ, h ∈ H →
      derivativeChart (d+3) n y g ∧ exp (-y) ≤ ‖𝔼 x, f x * star (f (x+h)) * star (g x)‖ := by
    by_cases hh : h ∈ H
    · have hb : ∀ x, ‖f x * star (f (x+h))‖ ≤ 1 := by
        intro x
        rw [norm_mul, norm_star]
        exact mul_le_one₀ (hf x) (norm_nonneg _) (hf _)
      obtain ⟨g, ⟨l,w,P,b,L,hw,hi,hP,hu,hs,hlip,hcost,hrep⟩, hc⟩ :=
        hyp n (2*p+1) (by linarith only [hp]) (fun x => f x * star (f (x+h))) hb
          (fun hF => hF.elim) (hsmall.trans (hmass h hh))
      exact ⟨g, fun _ => ⟨⟨l,w,P,b,L,hw,hi,hP,hu,hs,hlip,hcost.trans hy₀,hrep⟩,
        (exp_le_exp.mpr (neg_le_neg hy₀)).trans hc⟩⟩
    · exact ⟨0, fun hmem => (hh hmem).elim⟩
  choose g hg using existsTest
  let v (h x : ZMod n) : ℝ := (g h x).re
  have real_test (h) (hh : h ∈ H) (x) :
      g h x = (v h x : ℂ) ∧ v h x ∈ Icc 0 1 := by
    obtain ⟨l,w,P,b,L,_,_,_,hb,hs,_,_,hrep⟩ := (hg h hh).1
    dsimp only [v]
    rw [hrep]
    simp only [Complex.ofReal_re, true_and]
    exact LowerTestStep.periodized_bump_mem
      (fun i z => aeval (Sum.elim (fun _ : Unit => (x.val : ℝ)) (fun j => (z j : ℝ))) (P i)) b hb hs
  have hv (h) (hh : h ∈ H) :
      exp (-y) ≤ ‖𝔼 x, f x * star (f (x+h)) * (v h x : ℂ)‖ := by
    simpa only [fun x => (real_test h hh x).1, Complex.star_def, Complex.conj_ofReal] using (hg h hh).2
  obtain ⟨T, hT, hquad⟩ := LowerTestStep.derivative_tests f H v (exp_pos (-y)) hf
    (fun h hh x => (real_test h hh x).2) (by simpa [ZMod.card] using hH) hv
  refine ⟨H,g,T, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hmono (by positivity)).trans hH
  · simp only [ZMod.card] at hT
    exact (mul_le_mul_of_nonneg_right hcut (by positivity)).trans hT
  · intro h hh
    refine ⟨?_, ?_⟩
    · obtain ⟨l,w,P,b,L,hw,hi,hP,hu,hs,hlip,hcost,hrep⟩ := (hg h hh).1
      exact ⟨l,w,P,b,L,hw,hi,hP,hu,hs,hlip,hcost.trans hy,hrep⟩
    · calc
        exp (-Y) ≤ ‖𝔼 x, f x * star (f (x+h)) * (v h x : ℂ)‖ := hmono.trans (hv h hh)
        _ = ‖𝔼 x, f (x+h) * star (f x) * (v h x : ℂ)‖ := (LowerTestStep.reverse_norm f h (v h)).symm
        _ = _ := by simp only [fun x => (real_test h hh x).1, Complex.star_def, Complex.conj_ofReal]
  · intro a b c ht
    obtain ⟨ha,hb,hc,hd,hbound⟩ := hquad (a,b,c) ht
    refine ⟨ha,hb,hc,hd,?_⟩
    simpa only [fun x => (real_test b ha x).1, fun x => (real_test (b-a) hb x).1,
      fun x => (real_test c hc x).1, fun x => (real_test (c-a) hd x).1] using hcut.trans hbound
