import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1

open Real Filter MvPolynomial Erdos142 Set
open scoped BigOperators NNReal Topology Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R3

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧
      (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧ Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
        (f (fun i => (u i+q*(t i).val : ℕ))-b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
          (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) →
    (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∀ κ ∈ Ioo (0:ℝ) 1, ∃ E : ℕ, 2 ≤ E ∧ ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → (n:ℝ) ≤ x →
    exp (-x) ≤ a → a ≤ b → b ≤ 1 → P x a b D → ∀ (N : ℕ) (V : Finset ℕ), 1 < N → V.Nonempty →
    V ⊆ Finset.range N → (¬ ∃ u q : ℕ, 0 < q ∧ ∀ i < k, u+i*q ∈ V) → (V.card:ℝ)/N = 2*a →
    exp ((2+x)^E) ≤ N → Q Unit ((2+x)^E) (κ*b) (fun _ => N) (fun t => if (t ()).toNat ∈ V then 1 else 0) D

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
  let s := k-2
  let n := (s+1)*(s+3)
  let Q := fun (I : Type) [Fintype I] (x b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ) (D : ℕ) =>
    ∃ (q d : ℕ) (M u : I → ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (I ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), 0 < q ∧ (∀ i j, j < M i → u i+q*j < N i) ∧
      (∀ i, exp (-x)*N i ≤ M i) ∧ d ≤ D ∧ Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim (fun _ => 1)
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      d+log (1+(L:ℝ)) ≤ x ∧ exp (-x) ≤ 𝔼 t : (i : I) → Fin (M i),
        (f (fun i => (u i+q*(t i).val : ℕ))-b)*∑' z : Fin d → ℤ, φ (fun i => (z i:ℝ)-aeval
          (Sum.elim (fun j => ((t j).val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  let P := fun (x a b : ℝ) (D : ℕ) =>
    ∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → Function.Injective N → (∀ i j, N i ≤ 2^(n+1)*N j) →
    (∀ i, exp x ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
    let B := Fintype.piFinset fun i => Finset.Ico (0:ℤ) (N i)
    let S := {z | z ∈ B ∧ f z ≠ 0}
    (∀ z ∈ B, f z ∈ Icc 0 1) → (∀ u v : Fin n → ℤ, v ≠ 0 → ∃ i : Fin k, u+(i.val:ℤ) • v ∉ S) →
    a ≤ 𝔼 z ∈ B, f z → Q (Fin n) x b N f D
  ∀ κ ∈ Ioo (0:ℝ) 1, ∃ E : ℕ, 2 ≤ E ∧ ∀ (x a b : ℝ) (D : ℕ), 2 ≤ x → (n:ℝ) ≤ x →
    exp (-x) ≤ a → a ≤ b → b ≤ 1 → P x a b D → ∀ G : ℝ, b = G*a → 1 ≤ G → G*b ≤ 1 →
    P x b (G*b) D → P ((2+x)^(E+1)) a (κ*G*b) ((s+1)*D)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro slice gain k hk s n Q P H hH
  have hpos : 0 < H := zero_lt_one.trans hH
  have hi : 0 < H⁻¹ := inv_pos.mpr hpos
  have hi_lt : H⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hpos).2 (by simpa only [one_mul] using hH)
  have hr₀ := Real.sqrt_nonneg (H⁻¹)
  have hr₁ : sqrt (H⁻¹) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hi.le hi_lt
  let κ : ℝ := (1 + sqrt (H⁻¹))/2
  have hκ₀ : 0 < κ := by
    dsimp only [κ]
    linarith only [hr₀]
  have hκ₁ : κ < 1 := by
    dsimp only [κ]
    linarith only [hr₁]
  have hrκ : sqrt (H⁻¹) ≤ κ := by
    dsimp only [κ]
    linarith only [hr₁]
  have hsq : H⁻¹ ≤ κ^2 := calc
    H⁻¹ = (sqrt (H⁻¹))^2 := (Real.sq_sqrt hi.le).symm
    _ ≤ κ^2 := pow_le_pow_left₀ hr₀ hrκ 2
  have hprod : 1 ≤ κ^2*H := calc
    1 = H⁻¹*H := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ κ^2*H := mul_le_mul_of_nonneg_right hsq hpos.le
  have hκ : κ ∈ Ioo (0:ℝ) 1 := ⟨hκ₀, hκ₁⟩
  obtain ⟨E₁, he₁, hs⟩ := slice k hk κ hκ
  obtain ⟨E₂, he₂, hg⟩ := gain k hk κ hκ
  let E := max E₁ E₂
  have hm₁ : E₁ ≤ E := le_max_left _ _
  have hm₂ : E₂ ≤ E := le_max_right _ _
  have grow (I : Type) [Fintype I] (y z b : ℝ) (N : I → ℕ) (f : (I → ℤ) → ℝ)
      (D : ℕ) (hyz : y ≤ z) : Q I y b N f D → Q I z b N f D := by
    rintro ⟨q, d, M, u, w, R, φ, L, hq, hu, hM, hd, hw, hwb, hR, hφ, hφs, hL, hc, hv⟩
    have he : exp (-z) ≤ exp (-y) := Real.exp_le_exp.mpr (neg_le_neg hyz)
    refine ⟨q, d, M, u, w, R, φ, L, hq, hu, ?_, hd, hw, hwb, hR, hφ, hφs, hL,
      hc.trans hyz, he.trans hv⟩
    intro i
    exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (N i))).trans (hM i)
  have liftP (y z a b : ℝ) (D : ℕ) (hyz : y ≤ z) (h : P y a b D) : P z a b D := by
    refine fun N hprime hinj hcomp hsize f hf hfree hav => ?_
    have hsmall : ∀ i, exp y ≤ (N i : ℝ) :=
      fun i => (Real.exp_le_exp.mpr hyz).trans (hsize i)
    exact grow (Fin n) y z b N f D hyz (h N hprime hinj hcomp hsmall f hf hfree hav)
  refine ⟨κ, E, hκ₀, hκ₁, hprod, he₁.trans hm₁, ?_⟩
  intro x a b D hx hn ha hab hb hp
  have hbase : 1 ≤ 2+x := by linarith only [hx]
  constructor
  · intro N V hN hV hsub hfree hcard hsize
    have hy : (2+x)^E₁ ≤ (2+x)^E := pow_le_pow_right₀ hbase hm₁
    have hsmall : exp ((2+x)^E₁) ≤ (N : ℝ) := (Real.exp_le_exp.mpr hy).trans hsize
    let f : (Unit → ℤ) → ℝ := fun t => if (t ()).toNat ∈ V then 1 else 0
    exact grow Unit ((2+x)^E₁) ((2+x)^E) (κ*b) (fun _ => N) f D hy
      (hs x a b D hx hn ha hab hb hp N V hN hV hsub hfree hcard hsmall)
  · intro G heq hG hGb hstep
    have hy : (2+x)^(E₂+1) ≤ (2+x)^(E+1) :=
      pow_le_pow_right₀ hbase (Nat.succ_le_succ hm₂)
    exact liftP ((2+x)^(E₂+1)) ((2+x)^(E+1)) a (κ*G*b) ((s+1)*D) hy
      (hg x a b D hx hn ha hab hb hp G heq hG hGb hstep)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1
