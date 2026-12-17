import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- The guard needs the imported parent .olean on its Lean search path.
-- Build the parent module before this file; its absence is an import error.

open Real Set MvPolynomial
open scoped BigOperators Pointwise NNReal

def H1 : Prop :=
 (∀ (N : ℕ) [NeZero N] (A S L M : Finset (ZMod N)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q : ℕ, 0 < q → ∀ e > (0:ℝ),
 let m := ⌈1+log (max 1 ((M.card:ℝ)/L.card))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod N)) (f : ZMod N → ℝ) x => (∑ b ∈ B, f (x-b))/B.card
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (A.card:ℝ)^k/2*S.card/(A+S).card^k ≤ T.card ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) →
 ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ),
 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 let T := fun (s : ℕ) (r : ℝ) (v : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧ LipschitzOnWith L b (Metric.ball 0 (1/4)) ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, v u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∀ (f J : ZMod N → ℝ) (g : ℝ), f ∈ Icc 0 (fun _ => exp p) → J ∈ Icc 0 (fun _ => exp p) → g ∈ Icc 1 (exp p) →
 (∀ v, T 1 ((p+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((p+2)^C))) →
 ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T 0 p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p)

def H2 : Prop :=
 (∀ (N : ℕ) [NeZero N] (A S L M : Finset (ZMod N)), A.Nonempty → S.Nonempty → L.Nonempty →
 ∀ q : ℕ, 0 < q → ∀ e > (0:ℝ),
 let m := ⌈1+log (max 1 ((M.card:ℝ)/L.card))⌉₊
 let k := ⌈256*(m:ℝ)/((e/q)/exp 1)^2⌉₊
 let a := fun (B : Finset (ZMod N)) (f : ZMod N → ℝ) x => (∑ b ∈ B, f (x-b))/B.card
 let u := a L (a A (fun x => if x ∈ M then 1 else 0))
 ∃ T ⊆ S, ∃ z ∈ T, (A.card:ℝ)^k/2*S.card/(A+S).card^k ≤ T.card ∧
 ∀ x, |((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x| ≤ e) →
 ∀ s : ℕ, 2 ≤ s → ∀ ε ∈ Ioo (0:ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ),
 2 ≤ p → Odd N → exp ((p+2)^C) ≤ N →
 let T := fun (t : ℕ) (r : ℝ) (v : ZMod N → ℝ) => ∃ (d : ℕ) (w : Fin d → ℕ)
 (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ) (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
 Monotone w ∧ (∀ i, w i ∈ Icc 1 t) ∧
 (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
 (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧ (∀ z, b z ∈ Icc 0 1) ∧
 (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧ LipschitzOnWith L b (Metric.ball 0 (1/4)) ∧ d+log (2+L) ≤ r ∧
 ∀ u : ZMod N, v u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
 (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
 ∀ (f J : ZMod N → ℝ) (g : ℝ), f ∈ Icc 0 (fun _ => exp p) → J ∈ Icc 0 (fun _ => exp p) → g ∈ Icc 1 (exp p) →
 (∀ v, T s ((p+2)^C) v → (𝔼 x, (f x-g)*v x) ≤ exp (-((p+2)^C))) →
 ∃ E : Finset (ZMod N), (E.card:ℝ) ≤ exp (-p)*N ∧ ∀ h ∉ E, ∀ v,
 T (s-1) p v → (𝔼 x, (f x-(1+ε)*g)*J (x+h)*v (h+x)) ≤ exp (-p)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro base higher
  classical
  let T (N : ℕ) [NeZero N] (s : ℕ) (r : ℝ) : Set (ZMod N → ℝ) := fun v =>
    ∃ (d : ℕ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1
        (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 3/16) ∧
      LipschitzOnWith L b (Metric.ball 0 (1/4)) ∧ d+log (2+L) ≤ r ∧
      ∀ u : ZMod N, v u = ∑' z : Fin d → ℤ, b (fun i => (z i:ℝ)-aeval
        (Sum.elim (fun _ => (u.val:ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le):ℝ))) (P i))
  have inc : ∀ (N : ℕ) [NeZero N] (s : ℕ) (p q : ℝ) (v : ZMod N → ℝ),
      p ≤ q → T N s p v → T N s q v := by
    intro N _ s p q v hp hv
    obtain ⟨d,w,P,b,L,hw,hi,hP,hb,hs,hl,hc,he⟩ := hv
    exact ⟨d,w,P,b,L,hw,hi,hP,hb,hs,hl,hc.trans hp,he⟩
  refine ⟨@T, ⟨?_, @inc, ?_⟩, ?_, ?_⟩
  · intro N _ s r hr
    refine ⟨0, (Fin.elim0 : Fin 0 → ℕ), (fun i => Fin.elim0 i),
      (fun _ => (1 : ℝ)), 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro z
      exact ⟨zero_le_one, le_rfl⟩
    · intro z hz i
      exact Fin.elim0 i
    · intro x hx y hy
      simp
    · have hlog : log (2 : ℝ) ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa using hlog.trans hr
    · intro u
      change (1 : ℝ) = ∑' _z : Fin 0 → ℤ, (1 : ℝ)
      symm
      apply tsum_eq_single (Fin.elim0 : Fin 0 → ℤ)
      intro z hz
      exact (hz (funext fun i => Fin.elim0 i)).elim
  · intro ap s hs
    by_cases h : s = 1
    · subst s
      exact base ap
    · exact higher ap s (by omega)
  · intro N _ s q v hv
    obtain ⟨d,w,P,b,L,hw,hi,hP,hb,hs,hl,hc,he⟩ := hv
    intro u
    change 0 ≤ v u
    rw [he u]
    exact tsum_nonneg (fun z => (hb _).1)
  · intro s hs
    refine ⟨2, by decide, ?_⟩
    intro N _ q hq v hv
    have hcost : q ≤ (q+2)^2 := by nlinarith [sq_nonneg q]
    have hcount : (1 : ℝ) ≤ exp ((q+2)^2) := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (sq_nonneg (q+2)))
    refine ⟨1, by decide, ?_, (fun _ => v), ?_, ?_⟩
    · simpa only [Nat.cast_one] using hcount
    · intro j
      exact inc N s q ((q+2)^2) v hcost hv
    · intro u
      simp

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
