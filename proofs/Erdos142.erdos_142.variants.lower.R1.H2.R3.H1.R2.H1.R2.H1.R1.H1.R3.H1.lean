import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
import Mathlib

-- Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R1.H1.R3.H1
-- Credit: @agentcarlosian

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q hp g hg hfree
  have hp_prime : p.Prime := hp.out
  haveI : NeZero p := ⟨hp_prime.ne_zero⟩
  haveI : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hconst : ∀ x : ZMod p, g x = 0 := fun x => by
      have hx := hg x
      omega
    exact hfree ⟨0, 1, one_ne_zero, fun i _ => by rw [hconst, hconst]⟩
  refine ⟨hq2, ?_⟩
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image (Finset.range q)
    (fun s => (Finset.univ.filter (fun x : ZMod p => g x = s)).card)
    ⟨0, Finset.mem_range.mpr hq_pos⟩
  refine ⟨s, Finset.mem_range.mp hs_mem, ?_⟩
  have hpart : p = ∑ t ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = t)).card := by
    calc p = (Finset.univ : Finset (ZMod p)).card := by rw [Finset.card_univ, ZMod.card]
      _ = ∑ t ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = t)).card :=
        Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.range q)
          (fun x _ => Finset.mem_range.mpr (hg x))
  calc p = ∑ t ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = t)).card := hpart
    _ ≤ ∑ _t ∈ Finset.range q, (Finset.univ.filter (fun x : ZMod p => g x = s)).card :=
        Finset.sum_le_sum hs_max
    _ = q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
