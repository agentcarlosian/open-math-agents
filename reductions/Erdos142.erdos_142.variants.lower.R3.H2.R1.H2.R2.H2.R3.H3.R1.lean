import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R3
import Mathlib

/-! Isolate explicit constants A = 2 and c = 1/4 for the 6-AP U5 and k ≥ 7 interval steps. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R3_H3_R1

open Real Filter
open scoped BigOperators

/-- The six-term progression step from a lower bound on the fifth Gowers cube sum. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod q → ZMod q → ZMod q → ℝ :=
      fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ :=
      fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ :=
      fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
        ∑ h₅ : ZMod q, ∑ x : ZMod q, g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
    ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E

/-- The interval progression step with the same density threshold for every k ≥ 7. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (N : ℝ) * exp (-(1 / 4 : ℝ) * log (log (N : ℝ)) ^ (2 : ℝ)) < (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R3.H3 := by
  classical
  intro h6 hint
  constructor
  · refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with q hq
    intro _inst E
    dsimp only
    intro hdens _hspec
    refine Classical.byCases (fun hu => h6 q hq E hdens hu) (fun _ => ?_)
    -- Without the cube bound, lift E to [1,q] and use the first six terms of a seven-term AP.
    have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    let S := E.image (fun x : ZMod q => x.val + 1)
    have hcard : S.card = E.card := by
      apply Finset.card_image_of_injective
      intro x y hxy
      have hv : x.val = y.val := Nat.add_right_cancel hxy
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod q)) hv
    have hS : S ⊆ Finset.Icc 1 q := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt x⟩
    have lift_mem (y : ℕ) (hy : y ∈ S) : (y : ZMod q) - 1 ∈ E := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa [ZMod.natCast_zmod_val] using hx
    obtain ⟨a, d, hd, hprog⟩ :=
      hint 7 (by decide) q hq S hS (by simpa only [hcard] using hdens)
    have ha : a ∈ S := by simpa using hprog 0 (by decide)
    have had : a + d ∈ S := by simpa using hprog 1 (by decide)
    have ha_pos := (Finset.mem_Icc.mp (hS ha)).1
    have had_le := (Finset.mem_Icc.mp (hS had)).2
    have hd_lt : d < q := by omega
    have hd_ne : (d : ZMod q) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hv
      omega
    refine ⟨(a : ZMod q) - 1, (d : ZMod q), hd_ne, ?_⟩
    intro i hi
    have heq : (a : ZMod q) - 1 + (i : ZMod q) * (d : ZMod q) =
        ((a + i * d : ℕ) : ZMod q) - 1 := by
      rw [Nat.cast_add, Nat.cast_mul]
      ring
    rw [heq]
    exact lift_mem _ (hprog i (by omega))
  · intro k _hk
    refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN
    intro S hS hdens
    obtain ⟨a, d, hd, hprog⟩ :=
      hint (max k 7) (le_max_right _ _) N hN S hS hdens
    exact ⟨a, d, hd, fun i hi => hprog i (lt_of_lt_of_le hi (le_max_left _ _))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R2_H2_R3_H3_R1
