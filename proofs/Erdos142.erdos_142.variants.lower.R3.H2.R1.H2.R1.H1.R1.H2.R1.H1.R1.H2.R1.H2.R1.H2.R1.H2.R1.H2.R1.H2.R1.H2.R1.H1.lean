import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
Canonical lowest-weight affine layer and normalized origin extraction for any positive-rank
triangular weighted polynomial system (corresponding to OAI
PolynomialPatch.exists_lowestLayer_prefix and LowestLayerModel.normalizedOrigin).
-/

open Real MvPolynomial Set
open scoped NNReal BigOperators Classical

private lemma monotone_lowest_prefix {r : ℕ} (hr : 0 < r) (w : Fin r → ℕ) (hw : Monotone w) :
    ∃ (D₀ : ℕ) (_ : D₀ ≤ r), 0 < D₀ ∧
      ∀ i : Fin r, (i.val < D₀ → w i = w ⟨0, hr⟩) ∧ (D₀ ≤ i.val → w ⟨0, hr⟩ < w i) := by
  let m := w ⟨0, hr⟩
  let P : ℕ → Prop := fun k => k = r ∨ ∃ hk : k < r, m < w ⟨k, hk⟩
  have hex : ∃ k, P k := ⟨r, Or.inl rfl⟩
  let D₀ := Nat.find hex
  have hDle : D₀ ≤ r := Nat.find_min' hex (Or.inl rfl)
  have hDpos : 0 < D₀ := by
    by_contra h0
    have hD0 : D₀ = 0 := by omega
    have hspec : P 0 := hD0 ▸ Nat.find_spec hex
    rcases hspec with h0r | ⟨_, hlt⟩
    · omega
    · exact lt_irrefl m hlt
  refine ⟨D₀, hDle, hDpos, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hnot : ¬ P i.val := Nat.find_min hex hi
    have hle1 : m ≤ w i := hw (show (⟨0, hr⟩ : Fin r) ≤ i from Nat.zero_le _)
    have hle2 : w i ≤ m := by
      by_contra hgt
      exact hnot (Or.inr ⟨i.isLt, Nat.lt_of_not_le hgt⟩)
    omega
  · have hne : D₀ ≠ r := by omega
    have hspec : P D₀ := Nat.find_spec hex
    rcases hspec with hEq | ⟨hDlt, hlt⟩
    · exact absurd hEq hne
    · exact lt_of_lt_of_le hlt (hw (show (⟨D₀, hDlt⟩ : Fin r) ≤ i from hi))

private lemma single_le_weight {α : Type*} (ω : α → ℕ) (μ : α →₀ ℕ) (v : α) :
    μ v * ω v ≤ Finsupp.weight ω μ := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hv : v ∈ μ.support
  · simpa only [smul_eq_mul] using
      (Finset.single_le_sum (f := fun a => μ a • ω a) (fun _ _ => Nat.zero_le _) hv)
  · rw [Finsupp.notMem_support_iff.mp hv, zero_mul]
    exact Nat.zero_le _

private lemma pair_le_weight {α : Type*} (ω : α → ℕ) (μ : α →₀ ℕ) {u v : α}
    (huv : u ≠ v) (hu : u ∈ μ.support) (hv : v ∈ μ.support) :
    μ u * ω u + μ v * ω v ≤ Finsupp.weight ω μ := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hsub : ({u, v} : Finset α) ⊆ μ.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun a => μ a • ω a) hsub
  rw [Finset.sum_pair huv] at hle
  simpa only [smul_eq_mul] using hle

private lemma weighted_monomial_classify {k m : ℕ} (hm : 1 ≤ m)
    {ω : Unit ⊕ Fin k → ℕ} (hωl : ω (Sum.inl ()) = 1) (hωr : ∀ j, ω (Sum.inr j) = m)
    {μ : (Unit ⊕ Fin k) →₀ ℕ} (hwt : Finsupp.weight ω μ ≤ m) :
    (∃ d ≤ m, μ = Finsupp.single (Sum.inl ()) d) ∨
      (∃ j : Fin k, μ = Finsupp.single (Sum.inr j) 1) := by
  by_cases hr : ∃ j : Fin k, μ (Sum.inr j) ≠ 0
  · right
    obtain ⟨j, hj⟩ := hr
    have hj_sup : Sum.inr j ∈ μ.support := Finsupp.mem_support_iff.mpr hj
    have hj_le : μ (Sum.inr j) * m ≤ m := by
      simpa only [hωr j] using (single_le_weight ω μ (Sum.inr j)).trans hwt
    have hj_pos : 1 ≤ μ (Sum.inr j) := Nat.pos_of_ne_zero hj
    have hj1 : μ (Sum.inr j) = 1 := by nlinarith
    refine ⟨j, ?_⟩
    ext v
    by_cases hv : v = Sum.inr j
    · subst hv; simp [hj1]
    · rw [Finsupp.single_eq_of_ne hv]
      by_contra hvn
      have hv_sup : v ∈ μ.support := Finsupp.mem_support_iff.mpr hvn
      have hωv : 1 ≤ ω v := by
        rcases v with ⟨⟩ | j'
        · simp [hωl]
        · simp [hωr, hm]
      have hpair := (pair_le_weight ω μ hv hv_sup hj_sup).trans hwt
      rw [hωr j, hj1, one_mul] at hpair
      have hpos : 1 ≤ μ v * ω v := Nat.mul_pos (Nat.pos_of_ne_zero hvn) (Nat.lt_of_lt_of_le Nat.zero_lt_one hωv)
      omega
  · left
    push Not at hr
    refine ⟨μ (Sum.inl ()), ?_, ?_⟩
    · have hle := (single_le_weight ω μ (Sum.inl ())).trans hwt
      rw [hωl, mul_one] at hle
      exact hle
    · ext v
      rcases v with ⟨⟩ | j
      · simp
      · simp [hr j]

private lemma lowest_row_affine {k m : ℕ} (hm : 1 ≤ m)
    {ω : Unit ⊕ Fin k → ℕ} (hωl : ω (Sum.inl ()) = 1) (hωr : ∀ j, ω (Sum.inr j) = m)
    (p : MvPolynomial (Unit ⊕ Fin k) ℝ)
    (hp : p ∈ restrictSupport ℝ {μ | Finsupp.weight ω μ ≤ m}) :
    let Q : Polynomial ℝ :=
      ∑ d ∈ Finset.range (m + 1),
        Polynomial.C (MvPolynomial.coeff (Finsupp.single (Sum.inl ()) d) p) * Polynomial.X ^ d
    let b : Fin k → ℝ := fun j => MvPolynomial.coeff (Finsupp.single (Sum.inr j) 1) p
    Q.natDegree ≤ m ∧
      ∀ (t : ℝ) (z : Fin k → ℝ),
        aeval (Sum.elim (fun _ => t) z) p = Q.eval t + ∑ j : Fin k, b j * z j := by
  intro Q b
  constructor
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
  · intro t z
    let f : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ => t) z
    let S₁ : Finset ((Unit ⊕ Fin k) →₀ ℕ) :=
      (Finset.range (m + 1)).image (fun d => Finsupp.single (Sum.inl () : Unit ⊕ Fin k) d)
    let S₂ : Finset ((Unit ⊕ Fin k) →₀ ℕ) :=
      (Finset.univ : Finset (Fin k)).image (fun j => Finsupp.single (Sum.inr j : Unit ⊕ Fin k) 1)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro μ h1 h2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h2
      have hval := congrFun (congrArg DFunLike.coe hEq) (Sum.inr j)
      simp at hval
    have hsub : p.support ⊆ S₁ ∪ S₂ := by
      intro μ hμ
      have hwt : Finsupp.weight ω μ ≤ m := (MvPolynomial.mem_restrictSupport_iff ℝ).mp hp hμ
      rcases weighted_monomial_classify hm hωl hωr hwt with ⟨d, hd, rfl⟩ | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (by omega), rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have haeval : aeval f p = ∑ μ ∈ p.support, MvPolynomial.coeff μ p * μ.prod (fun v e => f v ^ e) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    rw [haeval]
    have hsum_eq :
        (∑ μ ∈ p.support, MvPolynomial.coeff μ p * μ.prod (fun v e => f v ^ e)) =
        ∑ μ ∈ S₁ ∪ S₂, MvPolynomial.coeff μ p * μ.prod (fun v e => f v ^ e) := by
      apply Finset.sum_subset hsub
      intro μ _ hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hsum_eq, Finset.sum_union hdisj]
    have hS₁ : (∑ μ ∈ S₁, MvPolynomial.coeff μ p * μ.prod (fun v e => f v ^ e)) = Q.eval t := by
      rw [Finset.sum_image (fun d₁ _ d₂ _ h => by
        have hv := congrFun (congrArg DFunLike.coe h) (Sum.inl ())
        simpa using hv)]
      rw [show Q.eval t = ∑ d ∈ Finset.range (m + 1),
          MvPolynomial.coeff (Finsupp.single (Sum.inl ()) d) p * t ^ d by
        simp [Q, Polynomial.eval_finsetSum]]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hprod : (Finsupp.single (Sum.inl () : Unit ⊕ Fin k) d).prod (fun v e => f v ^ e) = t ^ d := by
        rw [Finsupp.prod_single_index (h := fun v e => f v ^ e) (pow_zero _)]
        rfl
      rw [hprod]
    have hS₂ : (∑ μ ∈ S₂, MvPolynomial.coeff μ p * μ.prod (fun v e => f v ^ e)) =
        ∑ j : Fin k, b j * z j := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => by
        by_contra hne
        have hv := congrFun (congrArg DFunLike.coe h) (Sum.inr j₁)
        have hne' : (Sum.inr j₂ : Unit ⊕ Fin k) ≠ Sum.inr j₁ := fun h' => hne (Sum.inr.inj h').symm
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne'.symm] at hv
        exact one_ne_zero hv)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod : (Finsupp.single (Sum.inr j : Unit ⊕ Fin k) 1).prod (fun v e => f v ^ e) = z j := by
        rw [Finsupp.prod_single_index (h := fun v e => f v ^ e) (pow_zero _), pow_one]
        rfl
      rw [hprod]
    rw [hS₁, hS₂]

private noncomputable def originNat {D₀ : ℕ} (B : Matrix (Fin D₀) (Fin D₀) ℝ)
    (Q : Fin D₀ → Polynomial ℝ) : ℕ → Polynomial ℝ
  | k =>
    if hk : k < D₀ then
      Q ⟨k, hk⟩ + ∑ j : Fin k,
        Polynomial.C (B ⟨k, hk⟩ ⟨j.val, lt_trans j.isLt hk⟩) * originNat B Q j.val
    else 0
termination_by k => k
decreasing_by exact j.isLt

private lemma originNat_eq {D₀ : ℕ} (B : Matrix (Fin D₀) (Fin D₀) ℝ)
    (Q : Fin D₀ → Polynomial ℝ) {k : ℕ} (hk : k < D₀) :
    originNat B Q k = Q ⟨k, hk⟩ + ∑ j : Fin k,
      Polynomial.C (B ⟨k, hk⟩ ⟨j.val, lt_trans j.isLt hk⟩) * originNat B Q j.val := by
  rw [originNat]
  exact dif_pos hk

private lemma originNat_natDegree_le {D₀ m : ℕ} (B : Matrix (Fin D₀) (Fin D₀) ℝ)
    (Q : Fin D₀ → Polynomial ℝ) (hQ : ∀ i, (Q i).natDegree ≤ m) :
    ∀ k, (originNat B Q k).natDegree ≤ m := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < D₀
    · rw [originNat_eq B Q hk]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (hQ ⟨k, hk⟩) ?_)
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (ih j.val j.isLt)
    · rw [originNat, dif_neg hk]
      simp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s r hr w P hw hwi hP
  obtain ⟨D₀, hD, hDpos, hsplit⟩ := monotone_lowest_prefix hr w hw
  let m := w ⟨0, hr⟩
  have hm1 : 1 ≤ m := (hwi ⟨0, hr⟩).1
  have hms : m ≤ s := (hwi ⟨0, hr⟩).2
  let Q : Fin D₀ → Polynomial ℝ := fun i =>
    ∑ d ∈ Finset.range (m + 1),
      Polynomial.C (MvPolynomial.coeff (Finsupp.single (Sum.inl ()) d)
        (P ⟨i.val, lt_of_lt_of_le i.isLt hD⟩)) * Polynomial.X ^ d
  let B : Matrix (Fin D₀) (Fin D₀) ℝ := fun i j =>
    if h : j.val < i.val then
      MvPolynomial.coeff (Finsupp.single (Sum.inr ⟨j.val, h⟩) 1)
        (P ⟨i.val, lt_of_lt_of_le i.isLt hD⟩)
    else 0
  have hrow : ∀ i : Fin D₀, (Q i).natDegree ≤ m ∧
      ∀ (t : ℝ) (z : Fin i.val → ℝ),
        aeval (Sum.elim (fun _ => t) z) (P ⟨i.val, lt_of_lt_of_le i.isLt hD⟩) =
          (Q i).eval t + ∑ j : Fin i.val, B i ⟨j.val, lt_trans j.isLt i.isLt⟩ * z j := by
    intro i
    let i' : Fin r := ⟨i.val, lt_of_lt_of_le i.isLt hD⟩
    have hwi' : w i' = m := (hsplit i').1 i.isLt
    let ω : Unit ⊕ Fin i'.val → ℕ :=
      Sum.elim (fun _ => 1) (fun j : Fin i'.val => w (j.castLE i'.isLt.le))
    have hωl : ω (Sum.inl ()) = 1 := rfl
    have hωr : ∀ j : Fin i'.val, ω (Sum.inr j) = m := fun j =>
      (hsplit (j.castLE i'.isLt.le)).1 (lt_trans j.isLt i.isLt)
    have hPi : P i' ∈ restrictSupport ℝ {μ | Finsupp.weight ω μ ≤ m} := by
      simpa only [ω, hwi'] using hP i'
    have haff := lowest_row_affine hm1 hωl hωr (P i') hPi
    refine ⟨haff.1, fun t z => ?_⟩
    rw [haff.2 t z]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [B]
    rw [dif_pos j.isLt]
  let O : Fin D₀ → Polynomial ℝ := fun i => originNat B Q i.val
  have hOdeg : ∀ i : Fin D₀, (O i).natDegree ≤ m :=
    fun i => originNat_natDegree_le B Q (fun j => (hrow j).1) i.val
  have hB : ∀ i j : Fin D₀, i ≤ j → B i j = 0 := by
    intro i j hij
    have hnot : ¬ j.val < i.val := not_lt.mpr hij
    simp only [B, dif_neg hnot]
  refine ⟨D₀, m, hD, B, O, hDpos, hm1, hms, hsplit, hB, hOdeg, ?_⟩
  intro i t z
  have hevalP := (hrow i).2 t (fun j : Fin i.val => z ⟨j.val, lt_trans j.isLt i.isLt⟩)
  have hOeq : (O i).eval t = (Q i).eval t + ∑ j : Fin i.val,
      B i ⟨j.val, lt_trans j.isLt i.isLt⟩ * (O ⟨j.val, lt_trans j.isLt i.isLt⟩).eval t := by
    change (originNat B Q i.val).eval t = _
    rw [originNat_eq B Q i.isLt, Polynomial.eval_add,
      Polynomial.eval_finsetSum (Finset.univ : Finset (Fin i.val)) _ t]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  rw [hevalP, hOeq]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring
