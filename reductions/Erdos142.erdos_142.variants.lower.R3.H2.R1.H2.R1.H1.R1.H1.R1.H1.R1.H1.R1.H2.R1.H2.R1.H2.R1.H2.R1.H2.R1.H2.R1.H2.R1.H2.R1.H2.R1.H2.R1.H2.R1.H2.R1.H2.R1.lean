import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @agentcarlosian

/-!
# Explicit Chart-Family Instantiation for `R3.H2.R1` Leaf A2

Instantiates the existential testing family `T s q` in `Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` as the nonnegative real
parts of degree-`s` triangular nilsequence chart bumps `A n s q` (with `K s = 0`), splitting
`Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` cleanly into two independent hypotheses:

- `H1`: Unconditional masked-character localization for single `A n s q` bumps (`y = (q + 2)^2`).
- `H2`: Shifted correlation bound given the cyclic inverse theorem `V`, stated directly over `A`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

/-- Masked-character localization for degree-`s` triangular chart bumps `A n s q`. -/
def H1 : Prop :=
  let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧ ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
  ∀ (n : ℕ+) (s : ℕ), 1 ≤ s → ∀ q ≥ (13:ℝ), ∀ v : ZMod n → ℂ, A n s q v →
  ∀ (c : AddChar (ZMod n) ℂ) (t : Bool × Bool) (F : ZMod n → ℝ),
  let y := (q+2)^2
  (exp (-q) ≤ 𝔼 u, F u*((1+(if t.2 then 1 else -1)*(if t.1 then (c u).re else (c u).im))/2)*(v u).re) →
  ∃ g, A n s y g ∧ exp (-y) ≤ 𝔼 u, F u*(g u).re

/-- Shifted correlation bound for triangular chart bumps `A` given the cyclic inverse theorem `V`. -/
def H2 : Prop :=
  let A (n : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n → ℂ) := ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧ (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧ ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
  let V := ∀ s ≥ 1, ∃ k : ℕ, 2 ≤ k ∧ ∀ (n : ℕ+) (p : ℝ), 2 ≤ p → ∀ f : ZMod n → ℂ, (∀ x, ‖f x‖ ≤ 1) → let d := s+1; let m := 𝔼 h : Fin d → ZMod n, 𝔼 x, ∏ v : Fin d → Bool, let z := f (x+∑ i, if v i then h i else 0); if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z; let y := (p+k)^k; exp (-p)^(2^d:ℕ) ≤ m.re → ∃ g, A n s y g ∧ exp (-y) ≤ ‖𝔼 x, f x*star (g x)‖
  ∃ C : ℕ → ℝ → ℕ, ∀ (n : ℕ+) (s : ℕ), 1 ≤ s → V →
  ∀ e ∈ Ioo (0:ℝ) 1, ∀ p ≥ (2:ℝ), let y := (p+2)^(C s e+2)
  Odd (n:ℕ) → exp y ≤ n → ∀ (f J : ZMod n → ℝ) (g : ℝ), let I := Icc (0:ZMod n → ℝ) (fun _ => exp p)
  f ∈ I → J ∈ I → g ∈ Icc 1 (exp p) → (∀ v, A n s y v → (𝔼 x, (f x-g)*(v x).re) ≤ exp (-y)) →
  ∃ E : Finset (ZMod n), (#E:ℝ) ≤ exp (-p)*n ∧ ∀ h ∉ E, ∀ v, A n (s-1) p v →
  (𝔼 x, (f x-(1+e)*g)*J (x+h)*(v (h+x)).re) ≤ exp (-p)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  have log_two_le_two : Real.log 2 ≤ 2 := by
    have h1' : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    linarith
  dsimp only [H1, H2, OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2] at h1 h2 ⊢
  obtain ⟨C, hC⟩ := h2
  refine ⟨fun _ => 0, C, ?_⟩
  intro n
  let A (n' : ℕ+) (s : ℕ) (y : ℝ) (g : ZMod n' → ℂ) : Prop :=
    ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧ d+log (2+L) ≤ y ∧
      ∀ u, g u = ((∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ)) (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
  have hA_mono : ∀ {s : ℕ} {q₁ q₂ : ℝ} {g : ZMod n → ℂ}, q₁ ≤ q₂ → A n s q₁ g → A n s q₂ g := by
    rintro s q₁ q₂ g hle ⟨d, w, P, b, L, hw, hws, hP, hb01, hbsupp, hLip, hcost, hval⟩
    exact ⟨d, w, P, b, L, hw, hws, hP, hb01, hbsupp, hLip, hcost.trans hle, hval⟩
  have hA_nonneg : ∀ {s : ℕ} {q : ℝ} {g : ZMod n → ℂ}, A n s q g → ∀ x, 0 ≤ (g x).re := by
    rintro s q g ⟨d, w, P, b, L, -, -, -, hb01, -, -, -, hval⟩ x
    rw [hval x, Complex.ofReal_re]
    exact tsum_nonneg (fun z => (hb01 _).1)
  let T : ℕ → ℝ →o Set (ZMod n → ℝ≥0) := fun s =>
    ⟨fun q => {v : ZMod n → ℝ≥0 | ∃ g, A n s q g ∧ ∀ x, (v x : ℝ) = (g x).re},
     fun q₁ q₂ hle v ⟨g, hg, hv⟩ => ⟨g, hA_mono hle hg, hv⟩⟩
  refine ⟨T, ?_, ?_⟩
  · intro s
    refine ⟨fun _ => (1 : ℂ), ?_, fun _ => by simp⟩
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun _ => 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro _; exact ⟨by norm_num, by norm_num⟩
    · intro _ _ i; exact Fin.elim0 i
    · exact LipschitzWith.const (1 : ℝ)
    · simpa using log_two_le_two
    · intro u
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℤ) (fun z hz => absurd (Subsingleton.elim z Fin.elim0) hz)]
      simp
  · intro s hs
    constructor
    · intro hV e he p hp hodd hn f J g hf hJ hg hcomp
      have hcomp' : ∀ v, A n s ((p + 2) ^ (C s e + 2)) v →
          (𝔼 x, (f x - g) * (v x).re) ≤ exp (-((p + 2) ^ (C s e + 2))) := by
        intro v hv
        let vnn : ZMod n → ℝ≥0 := fun x => ⟨(v x).re, hA_nonneg hv x⟩
        have hvnn : vnn ∈ T s ((p + 2) ^ (C s e + 2)) := ⟨v, hv, fun _ => rfl⟩
        exact hcomp vnn hvnn
      obtain ⟨E, hE, hbd⟩ := hC n s hs hV e he p hp hodd hn f J g hf hJ hg hcomp'
      refine ⟨E, hE, fun h hh v hv => ?_⟩
      obtain ⟨g₀, hg₀, hv_eq⟩ := hv
      simpa [hv_eq] using hbd h hh g₀ hg₀
    · intro q hq v hv c t F hcorr
      obtain ⟨g₀, hg₀, hv_eq⟩ := hv
      have hcorr' : exp (-q) ≤ 𝔼 u, F u * ((1 + (if t.2 then 1 else -1) *
          (if t.1 then (c u).re else (c u).im)) / 2) * (g₀ u).re := by
        simpa [hv_eq] using hcorr
      simpa using h1 n s hs q hq g₀ hg₀ c t F hcorr'

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
