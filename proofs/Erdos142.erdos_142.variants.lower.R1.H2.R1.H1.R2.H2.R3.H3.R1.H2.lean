import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R1

open Finset

-- Translate the representatives by one so the interval starts at one.
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨hp.ne'⟩
  let S := E.image fun x => x.val + 1
  have hs : S ⊆ Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨by omega, x.val_lt⟩
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨(Icc 1 p).card, ?_⟩
    rintro _ ⟨_, h, _, rfl⟩
    exact card_le_card h
  refine ⟨S, hs, ?_, card_image_of_injective _ (Nat.succ_injective.comp (ZMod.val_injective p))⟩
  intro T ht hT
  obtain ⟨a, d, hc, he⟩ := hT
  rw [he] at ht
  have mem (i : ℕ) (hi : i < k) : a + i * d ∈ S :=
    ht ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have sub : T ⊆ {a} := by
      rw [he]
      rintro x ⟨i, _, rfl⟩
      simp
    change T.encard = (k : ℕ∞) at hc
    have h := Set.encard_mono sub
    rw [hc, Set.encard_singleton] at h
    norm_cast at h
    omega
  have h := (mem_Icc.mp (hs (mem 0 (by omega)))).1
  have g := (mem_Icc.mp (hs (mem 1 (by omega)))).2
  simp at h g
  exfalso
  apply hE
  refine ⟨(a : ZMod p) - 1, d, ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro i hi
    obtain ⟨x, hx, eq⟩ := mem_image.mp (mem i hi)
    have e := congrArg (fun t : ℕ => (t : ZMod p)) eq
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val] at e
    rwa [sub_add_eq_add_sub, ← e, add_sub_cancel_right]
