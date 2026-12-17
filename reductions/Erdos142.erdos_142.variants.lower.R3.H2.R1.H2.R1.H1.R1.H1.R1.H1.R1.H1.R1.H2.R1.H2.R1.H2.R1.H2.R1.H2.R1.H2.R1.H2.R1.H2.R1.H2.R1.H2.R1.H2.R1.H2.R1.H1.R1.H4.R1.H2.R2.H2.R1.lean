import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
import Mathlib

/-! Factor the higher-degree inverse step (d+3 -> d+4) through multiplicative derivative correlations Q' (d+1). -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

set_option maxHeartbeats 1000000 in
def H1 : Prop :=
 let V(s:ℕ)(c:Prop)(q:Bool):=∃ k:ℕ,2≤k∧∀ (n:ℕ+)(p:ℝ),2≤p→
  let Z:=ZMod n
  ∀ f:Z→ℂ,(∀ x,‖f x‖≤1)→
  let d:=s+1
  let y:=(p+k)^k
  let e:=exp (-y)
  let m:ℂ:=𝔼 h:Fin d→Z,𝔼 x,∏ v:Fin d→Bool,
   let z:=f (x+∑ i,if v i then h i else 0)
   if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z
  (c→exp y≤(n:ℝ))→exp (-p)^(2^d:ℕ) ≤ m.re→
  let A(r:ℕ)(g:Z→ℂ):=∃(l:ℕ)(w:Fin l→ℕ)(P:(i:Fin l)→MvPolynomial (Unit⊕Fin i) ℝ)
   (b:(Fin l→ℝ)→ℝ)(L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 r)∧
   (∀ i,P i∈restrictSupport ℝ {m|Finsupp.weight (Sum.elim 1 fun j=>w (j.castLE i.isLt.le)) m≤w i})∧
   (∀ z,b z∈Icc 0 1)∧(∀ z,b z≠0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧l+log (2+L)≤y∧
   ∀ u,g u=((∑' z:Fin l→ℤ,b fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(ZMod.val u:ℝ)) fun j=>(z (j.castLE i.isLt.le):ℝ)) (P i)):ℝ)
  bif q then ∃(H:Finset Z)(g:Z→Z→ℂ)(T:Finset (Z×Z×Z)),e*(n:ℝ)≤#H∧e*(n:ℝ)^3≤#T∧
   (∀ h∈H,A (s-1) (g h)∧e≤‖𝔼 x,f (x+h)*star (f x)*star (g h x)‖)∧∀ a b c,(a,b,c)∈T→
   b∈H∧b-a∈H∧c∈H∧c-a∈H∧e≤‖𝔼 x,star (g b x)*g (b-a) (x+a)*g c x*star (g (c-a) (x+a))‖
  else ∃ g,A s g∧e≤‖𝔼 x,f x*star (g x)‖
 ∀ d:ℕ,V (d+3) False false→V (d+4) False true

set_option maxHeartbeats 1000000 in
def H2 : Prop :=
 let V(s:ℕ)(c:Prop)(q:Bool):=∃ k:ℕ,2≤k∧∀ (n:ℕ+)(p:ℝ),2≤p→
  let Z:=ZMod n
  ∀ f:Z→ℂ,(∀ x,‖f x‖≤1)→
  let d:=s+1
  let y:=(p+k)^k
  let e:=exp (-y)
  let m:ℂ:=𝔼 h:Fin d→Z,𝔼 x,∏ v:Fin d→Bool,
   let z:=f (x+∑ i,if v i then h i else 0)
   if (∑ i,if v i then 1 else 0:ℕ)%2=0 then z else star z
  (c→exp y≤(n:ℝ))→exp (-p)^(2^d:ℕ) ≤ m.re→
  let A(r:ℕ)(g:Z→ℂ):=∃(l:ℕ)(w:Fin l→ℕ)(P:(i:Fin l)→MvPolynomial (Unit⊕Fin i) ℝ)
   (b:(Fin l→ℝ)→ℝ)(L:ℝ≥0),Monotone w∧(∀ i,w i∈Icc 1 r)∧
   (∀ i,P i∈restrictSupport ℝ {m|Finsupp.weight (Sum.elim 1 fun j=>w (j.castLE i.isLt.le)) m≤w i})∧
   (∀ z,b z∈Icc 0 1)∧(∀ z,b z≠0→∀ i,|z i|≤1/4)∧LipschitzWith L b∧l+log (2+L)≤y∧
   ∀ u,g u=((∑' z:Fin l→ℤ,b fun i=>(z i:ℝ)-aeval (Sum.elim (fun _=>(ZMod.val u:ℝ)) fun j=>(z (j.castLE i.isLt.le):ℝ)) (P i)):ℝ)
  bif q then ∃(H:Finset Z)(g:Z→Z→ℂ)(T:Finset (Z×Z×Z)),e*(n:ℝ)≤#H∧e*(n:ℝ)^3≤#T∧
   (∀ h∈H,A (s-1) (g h)∧e≤‖𝔼 x,f (x+h)*star (f x)*star (g h x)‖)∧∀ a b c,(a,b,c)∈T→
   b∈H∧b-a∈H∧c∈H∧c-a∈H∧e≤‖𝔼 x,star (g b x)*g (b-a) (x+a)*g c x*star (g (c-a) (x+a))‖
  else ∃ g,A s g∧e≤‖𝔼 x,f x*star (g x)‖
 (∀ (n:ℕ+)(A S L M:Finset (ZMod n)),A.Nonempty→S.Nonempty→L.Nonempty→∀ q>(0:ℕ),∀ e>(0:ℝ),
 let k:=⌈256*(⌈1+log (max 1 ((#M:ℝ)/#L))⌉₊:ℝ)/((e/q)/exp 1)^2⌉₊
 let a (B:Finset (ZMod n))(f:ZMod n→ℝ) x:=(∑ b ∈ B,f (x-b))/#B
 let u:=a L (a A fun x=>if x∈M then 1 else 0)
 ∃ T⊆S,∃ z∈T,(#A:ℝ)^k/2*#S/#(A+S)^k≤#T∧∀ x,|((a (T.map (Equiv.subRight z).toEmbedding))^[q] u) x-u x|≤e)→
 (∀ (n:ℕ+) r (f:(Fin r→ℤ)→+ZMod n)(R:Fin r→ℕ),let w i:=(R i:ℤ)
 let D:=Finset.Icc (-w) w
 InjOn f D→∃ b:Basis (Fin r) ℤ f.toIntLinearMap.ker,∀ i j,|((b i).1 j:ℝ)|≤r*(2:ℝ)^(r*(r-1)/2+r)/(#D/(n:ℝ))*(R j+1))→
 (∀(G:Type)[Fintype G][AddCommGroup G](A:Finset G),let a:=#A
 let E:=A.addEnergy A
 ∃ S⊆A,E≤16*#S*a^2∧#(S-S)*E^6≤16384*a^18*#S)→∀ d:ℕ,V (d+3) False false→V (d+4) False true→V (d+4) True false

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H2 := by
  intro derive upgrade almost kernel energy d v
  exact upgrade almost kernel energy d v (derive d v)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1
