import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Below half the modulus, equality of two pair sums lifts to equality in the naturals.
This gives a constant step, with reversal if the lifted progression decreases. -/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro k N S hk hN hS
  obtain ⟨q, hq, hgt, hle⟩ :
      ∃ q : ℕ, q.Prime ∧ 2 * N < q ∧ q ≤ 2 * (2 * N) := by
    first
    | apply Nat.exists_prime_lt_and_le_two_mul <;> omega
    | obtain ⟨p, ha, hb, hc⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
      exact ⟨p, by assumption, by omega, by omega⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hNq : N < q := by omega
  have hb {x : ℕ} (hx : x ∈ S) : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
  have hval (x : ℕ) (hx : x < q) : (x : ZMod q).val = x := by
    first
    | exact ZMod.val_natCast_of_lt hx
    | rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hinj {x y : ℕ} (hx : x < q) (hy : y < q)
      (he : (x : ZMod q) = (y : ZMod q)) : x = y := by
    simpa only [hval x hx, hval y hy] using congrArg (fun z : ZMod q => z.val) he
  refine ⟨q, hq, hgt, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact hinj ((hb hx).trans_lt hNq) ((hb hy).trans_lt hNq) he
  · rintro ⟨a, d, hd, hap⟩
    let f (i : ℕ) : ℕ := (a + (i : ZMod q) * d).val
    have hf (i : ℕ) (hi : i < k) : f i ∈ S := by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hap i hi)
      change (x : ZMod q) = a + (i : ZMod q) * d at he
      change (a + (i : ZMod q) * d).val ∈ S
      rw [← he, hval x ((hb hx).trans_lt hNq)]
      exact hx
    have hcast (i : ℕ) : (f i : ZMod q) = a + (i : ZMod q) * d := by
      simp only [f, ZMod.natCast_zmod_val]
    have hneq : f 0 ≠ f 1 := by
      intro he
      apply hd
      have hc : a = a + d := by
        simpa only [hcast, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
          using congrArg (fun n : ℕ => (n : ZMod q)) he
      exact add_left_cancel (show a + d = a + 0 by simpa only [add_zero] using hc.symm)
    have hstep (i : ℕ) (hi : i + 1 < k) : f (i + 1) + f 0 = f i + f 1 := by
      apply hinj
      · have h₁ := hb (hf (i + 1) hi)
        have h₂ := hb (hf 0 (by omega))
        omega
      · have h₁ := hb (hf i (by omega))
        have h₂ := hb (hf 1 (by omega))
        omega
      · simp only [Nat.cast_add, hcast, Nat.cast_zero, Nat.cast_one] <;> ring
    by_cases hlt : f 0 < f 1
    · let t := f 1 - f 0
      have ht : f 0 + t = f 1 := by
        change f 0 + (f 1 - f 0) = f 1
        omega
      refine ⟨f 0, t, Nat.sub_pos_of_lt hlt, ?_⟩
      have heq : ∀ i : ℕ, i < k → f 0 + i * t = f i := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hi
          have hp := ih (by omega)
          have hs := hstep i hi
          rw [Nat.succ_mul]
          omega
      intro i hi
      rw [heq i hi]
      exact hf i hi
    · have hgt' : f 1 < f 0 := by omega
      let t := f 0 - f 1
      have ht : f 1 + t = f 0 := by
        change f 1 + (f 0 - f 1) = f 0
        omega
      refine ⟨f (k - 1), t, Nat.sub_pos_of_lt hgt', ?_⟩
      have heq : ∀ i : ℕ, i < k → f (k - 1) + i * t = f (k - 1 - i) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hi
          have hp := ih (by omega)
          have hj : k - 1 - (i + 1) + 1 = k - 1 - i := by omega
          have hs := hstep (k - 1 - (i + 1)) (by omega)
          rw [hj] at hs
          rw [Nat.succ_mul]
          omega
      intro i hi
      rw [heq i hi]
      exact hf _ (by omega)
