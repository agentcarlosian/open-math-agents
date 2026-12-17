import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Lowest-weight affine layer and normalized origin extraction for positive-rank interval
patches. Following OpenAI Progressions (Apache-2.0, revision 3344da59991e),
PolynomialPatch.exists_lowestLayer_prefix and LowestLayerModel.normalizedOrigin
(Polynomial/LowestPolynomialLayer.lean, Estimates/RelativePatchWeightDescent.lean,
Estimates/RelativePatchPositivePowerInduction.lean):
- H1: any positive-rank triangular weighted polynomial system splits canonically into its
  lowest-weight prefix of length D0 > 0 (all weights equal to m = w 0) and strictly heavier
  suffix (weights > m), and the lowest-weight prefix is represented by a strictly
  lower-triangular scalar matrix B and a degree-at-most-m univariate normalized origin vector O.
- H2: the remaining uniform low-mean positive-rank patch lifting step with this canonical
  lowest-weight affine model (D0, m, B, O) already extracted.
-/

open Real MvPolynomial Set
open scoped NNReal BigOperators
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (s r : ℕ), 0 < r → ∀ (w : Fin r → ℕ) (P : (i : Fin r) → MvPolynomial (Unit ⊕ Fin i.val) ℝ),
  Monotone w → (∀ i, 1 ≤ w i ∧ w i ≤ s) →
  (∀ i, P i ∈ restrictSupport ℝ {μ | Finsupp.weight (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) μ ≤ w i}) →
  ∃ (D₀ m : ℕ) (hD : D₀ ≤ r) (B : Matrix (Fin D₀) (Fin D₀) ℝ) (O : Fin D₀ → Polynomial ℝ),
  0 < D₀ ∧ 1 ≤ m ∧ m ≤ s ∧ (∀ i : Fin r, (i.val < D₀ → w i = m) ∧ (D₀ ≤ i.val → m < w i)) ∧
  (∀ i j, i ≤ j → B i j = 0) ∧ (∀ i, (O i).natDegree ≤ m) ∧
  ∀ (i : Fin D₀) (t : ℝ) (z : Fin D₀ → ℝ),
    z i - aeval (Sum.elim (fun _ => t) (fun j : Fin i.val => z ⟨j.val, lt_trans j.isLt i.isLt⟩)) (P ⟨i.val, lt_of_lt_of_le i.isLt hD⟩) =
    (z i - (O i).eval t) - ∑ j : Fin i.val, B i ⟨j.val, lt_trans j.isLt i.isLt⟩ * (z ⟨j.val, lt_trans j.isLt i.isLt⟩ - (O ⟨j.val, lt_trans j.isLt i.isLt⟩).eval t)

def H2 : Prop :=
  ∀ k:ℕ,4≤ k→ 
  let P0:=fun (d:ℕ) (U:ℝ) (w:Fin d→ ℕ) (P:(i:Fin d)→ MvPolynomial (Unit⊕Fin i.val) ℝ) (φ:(Fin d→ ℝ)→ ℝ) (L:ℝ≥0) (g:ℕ→ ℝ)=>
    Monotone w∧(∀ i,1≤ w i∧w i≤ k-2)∧(∀ i,P i∈restrictSupport ℝ {μ | Finsupp.weight (Sum.elim (fun _=>1) (fun j:Fin i.val=>w (j.castLE i.isLt.le))) μ≤ w i})∧
    (∀ x,0≤ φ x∧φ x≤ 1)∧(∀ x,φ x ≠ 0→ ∀ i,|x i|≤ 1/4)∧LipschitzWith L φ∧(L:ℝ)+1≤ exp U∧
    ∀ t,g t=∑' z:Fin d→ ℤ,φ (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(t:ℝ)) (fun j:Fin i.val=>(z (j.castLE i.isLt.le):ℝ))) (P i))
  let ok:=fun (N:ℕ) (f:ℕ→ ℝ)=>(∀ i<N,f i∈Icc 0 1)∧¬∃ u v:ℕ,0<v∧∀ j<k,u+j*v<N∧f (u+j*v) ≠ 0
  let result:=fun (N:ℕ) (f:ℕ→ ℝ) (x b:ℝ) (D:ℕ)=>∃ (d M u v:ℕ) (g:ℕ→ ℝ),(∃ w P φ L,P0 d (x-d) w P φ L g)∧d≤ D∧0<v∧(∀ i<M,u+v*i<N)∧exp (-x)*N≤ M∧exp (-x)≤ 𝔼 i:Fin M,(f (u+v*i.val)-b)*g i.val
  ∀ τ:ℝ,0<τ→ τ≤ 1/2→ ∃ E:ℕ,3≤ E∧∀ (x a b:ℝ) (D:ℕ),2≤ x→ exp (-x)≤ a→ a≤ b→ b≤ 1→ 
  (∀ N f,Nat.Prime N→ exp x≤ N→ ok N f→ a≤ 𝔼 i:Fin N,f i.val→ result N f x b D)→ 
  ∀ (N:ℕ) f,Nat.Prime N→ exp ((2+x)^E)≤ N→ ok N f→ (𝔼 i:Fin N,f i.val)<a→ 
  ∀ r w P φ L g,0<r→ P0 r (x-r) w P φ L g→ 
  ∀ (D₀ m:ℕ) (hD:D₀≤ r) (B:Matrix (Fin D₀) (Fin D₀) ℝ) (O:Fin D₀→ Polynomial ℝ),
  0<D₀→ 1≤ m→ m≤ k-2→ (∀ i:Fin r,(i.val<D₀→ w i=m)∧(D₀≤ i.val→ m<w i))→ 
  (∀ i j,i≤ j→ B i j=0)→ (∀ i,(O i).natDegree≤ m)→ 
  (∀ (i:Fin D₀) (t:ℝ) (z:Fin D₀→ ℝ),z i-aeval (Sum.elim (fun _=>t) (fun j:Fin i.val=>z ⟨j.val,lt_trans j.isLt i.isLt⟩)) (P ⟨i.val,lt_of_lt_of_le i.isLt hD⟩)=(z i-(O i).eval t)-∑ j:Fin i.val,B i ⟨j.val,lt_trans j.isLt i.isLt⟩*(z ⟨j.val,lt_trans j.isLt i.isLt⟩-(O ⟨j.val,lt_trans j.isLt i.isLt⟩).eval t))→ 
  exp (-x)≤ (𝔼 i:Fin N,(f i.val-a)*g i.val)→ 
  ∀ t∈Ioc (0:ℝ) 1,exp (-x)≤ (𝔼 i:Fin N,if t≤ g i.val then f i.val-a else 0)→ 
  (∀ (y:ℝ) (M u q:ℕ),x≤ y→ 0<q→ (∀ i<M,u+q*i<N)→ exp ((2+y)^2-(2+x)^E)*N≤ M→ (𝔼 i:Fin M,f (u+q*i.val))<a+exp (-y))→ 
  result N f ((2+x)^E) ((1-τ)^(k-1)*b) (D+(k-2)*r)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hlayer hlift
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  intro k hk patch ok result τ hτ hτhalf
  obtain ⟨E, hE, hstep⟩ := hlift k hk τ hτ hτhalf
  refine ⟨E, hE, ?_⟩
  intro x a b D hx ha hab hb habs N f hprime hN hf hmean r g hr hpatch hscore t ht hcut hunif
  obtain ⟨w, P, φ, L, hw, hwi, hP, hφ, hsupp, hLip, hL, hg⟩ := hpatch
  obtain ⟨D₀, m, hD, B, O, hD0pos, hm1, hmk, hsplit, hB, hOdeg, hres⟩ :=
    hlayer (k - 2) r hr w P hw hwi hP
  exact hstep x a b D hx ha hab hb habs N f hprime hN hf hmean
    r w P φ L g hr ⟨hw, hwi, hP, hφ, hsupp, hLip, hL, hg⟩
    D₀ m hD B O hD0pos hm1 hmk hsplit hB hOdeg hres hscore t ht hcut hunif

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
