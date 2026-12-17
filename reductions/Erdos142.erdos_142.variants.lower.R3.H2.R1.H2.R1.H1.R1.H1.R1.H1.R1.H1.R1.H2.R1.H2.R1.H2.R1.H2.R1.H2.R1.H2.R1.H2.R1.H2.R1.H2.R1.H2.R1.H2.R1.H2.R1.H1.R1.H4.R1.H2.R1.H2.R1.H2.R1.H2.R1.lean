import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Instantiation of the existential twist family for the large-modulus degree step of the cyclic
inverse theorem. We instantiate the twist class as bounded-norm finite linear combinations of at
most exp y degree-s scalar charts with unit-bounded complex coefficients. This splits the
existential twist obligation into:
- H1: pigeonhole correlation transfer from a bounded-size combination of scalar charts to a single
  scalar chart of the same degree with polynomial budget upgrade;
- H2: the mixed-primitive Gowers twisting step (corresponding to exists_mixed_primitive_gowers
  combined with native niltest chart partition into scalar polynomial patches in openai/math,
  Apache-2.0, revision 3344da59991e).
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
 (b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
 (∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤w i})∧
 (∀ z,b z∈Icc 0 1)∧(∀ z,b z ≠ 0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤y∧
 ∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 ∀ s:ℕ,∃ K:ℕ,2≤K∧∀ (n:ℕ+) (y r:ℝ),y≤r→
 ∀ (m:ℕ) (c:Fin m→ℂ) (g:Fin m→ZMod n→ℂ),(m:ℝ)≤exp y→(∀ j,‖c j‖≤1)→(∀ j,A n (s+1) y (g j))→
 ∀ F:ZMod n→ℂ,(∀ x,‖F x‖≤1)→exp (-r)≤‖𝔼 x,F x*∑ j,c j*g j x‖→
 ∃ h,A n (s+1) ((r+K)^K) h∧exp (-(r+K)^K)≤‖𝔼 x,F x*h x‖

def H2 : Prop :=
 let A (n:ℕ+) (s:ℕ) (y:ℝ) (g:ZMod n→ℂ):=∃ (d:ℕ) (w:Fin d→ℕ) (P:(i:Fin d)→MvPolynomial (Unit⊕Fin i) ℝ)
 (b:(Fin d→ℝ)→ℝ) (L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 s)∧
 (∀ i,P i∈restrictSupport ℝ {m | Finsupp.weight (Sum.elim 1 (fun j=>w (j.castLE i.isLt.le))) m≤w i})∧
 (∀ z,b z∈Icc 0 1)∧(∀ z,b z ≠ 0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧d+log (2+L)≤y∧
 ∀ u,g u=((∑' z:Fin d→ℤ,b (fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(u.val:ℝ)) (fun j=>(z (j.castLE i.isLt.le):ℝ))) (P i))):ℝ)
 let M (n:ℕ+) (D:ℕ) (f:ZMod n→ℂ):=(𝔼 h:Fin D→ZMod n,𝔼 x,∏ v:Fin D→Bool,
  (let z:=f (x+∑ i,if v i then h i else 0)
  if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z)).re
 let U (R:(n:ℕ+)→ℝ→(ZMod n→ℂ)→ℝ→Prop):=∃ k:ℕ,2≤k∧∀ (n:ℕ+) (p:ℝ),2≤p→∀ f:ZMod n→ℂ,(∀ x,‖f x‖≤1)→R n p f ((p+k)^k)
 let V (s:ℕ) (c:Prop):=U fun n p f y=>(c→exp y≤(n:ℝ))→exp (-p)^(2^(s+1):ℕ)≤M n (s+1) f→∃ g,A n s y g∧exp (-y)≤‖𝔼 x,f x*star (g x)‖
 let Q' (d:ℕ):=U fun n p f y=>exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→∃ (H:Finset (ZMod n)) (g:ZMod n→ZMod n→ℂ) (T:Finset (ZMod n×ZMod n×ZMod n)),exp (-y)*n≤#H∧
  (∀ h∈H,A n (d+2) y (g h)∧exp (-y)≤‖𝔼 x,f x*star (f (x+h))*star (g h x)‖)∧exp (-y)*(n:ℝ)^3≤#T∧
  ∀ t∈T,t.2.1∈H∧t.2.1-t.1∈H∧t.2.2∈H∧t.2.2-t.1∈H∧
  exp (-y)≤‖𝔼 x,star (g t.2.1 x)*g (t.2.1-t.1) (x+t.1)*g t.2.2 x*star (g (t.2.2-t.1) (x+t.1))‖
 ∀ d:ℕ,V (d+2) False→Q' d→U fun n p f y=>exp y≤(n:ℝ)→exp (-p)^(2^(d+4):ℕ)≤M n (d+4) f→
  ∃ (τ:ZMod n→ℂ) (m:ℕ) (c:Fin m→ℂ) (g:Fin m→ZMod n→ℂ),(∀ x,‖τ x‖≤1)∧(m:ℝ)≤exp y∧(∀ j,‖c j‖≤1)∧
  (∀ j,A n (d+3) y (g j))∧(∀ x,τ x=∑ j,c j*g j x)∧exp (-y)^(2^(d+3):ℕ)≤M n (d+3) (fun x=>f x*τ x)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro htrans htwist
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2
  dsimp only [H1, H2] at htrans htwist
  intro A M U V Q'
  refine ⟨fun n s y => {τ : ZMod n → ℂ | (∀ x, ‖τ x‖ ≤ 1) ∧
    ∃ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → ZMod n → ℂ),
      (m : ℝ) ≤ exp y ∧ (∀ j, ‖c j‖ ≤ 1) ∧ (∀ j, A n s y (g j)) ∧
      ∀ x, τ x = ∑ j, c j * g j x}, ?_, ?_, ?_⟩
  · intro n s y τ hτ
    exact hτ.1
  · intro s
    obtain ⟨K, hK, hKprop⟩ := htrans s
    refine ⟨K, hK, ?_⟩
    intro n y r hyr τ ⟨_, m, c, g, hm, hc, hg, hτeq⟩ F hF hcorr
    have hcorr' : exp (-r) ≤ ‖𝔼 x, F x * ∑ j, c j * g j x‖ := by
      refine hcorr.trans_eq ?_
      congr 1
      apply Finset.expect_congr rfl
      intro x _
      rw [hτeq x]
    exact hKprop n y r hyr m c g hm hc hg F hF hcorr'
  · intro d hV hQ
    obtain ⟨k, hk, htw⟩ := htwist d hV hQ
    refine ⟨k, hk, ?_⟩
    intro n p hp f hf hlarge hM
    obtain ⟨τ, m, c, g, hτb, hm, hc, hg, hτeq, hmass⟩ := htw n p hp f hf hlarge hM
    exact ⟨τ, ⟨hτb, m, c, g, hm, hc, hg, hτeq⟩, hmass⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
