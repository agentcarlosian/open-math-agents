import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro k hk _ _ _ _ H H' hH' hHH hseed p hp a ha N hprime hinj hratio hN f _ _ hf hfree hmean
  have hb : H' * a ≤ H * a :=
    mul_le_mul_of_nonneg_right hHH ((Real.exp_pos (-p)).le.trans ha)
  obtain ⟨q, d, M, u, w, P, φ, L, hq, hu, hM, hd, hw, hr, hpoly, hφ, hsupp,
    hLip, hlog, hlast⟩ := hseed p hp a ha N hprime hinj hratio hN f hf hfree hmean
  refine ⟨q, d, M, u, w, P, φ, L, hq, hu, hM, hd, hw, hr, hpoly, hφ, hsupp,
    hLip, hlog, hlast.trans ?_⟩
  apply Finset.expect_le_expect
  intros
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hb _) (tsum_nonneg fun z => (hφ _).1)
