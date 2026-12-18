import Target
import Gy.Second

open GyH

private theorem den_rows (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (hc : ∀ i, 1 ≤ i → t x (i+1) ≤ t x i) (n : ℕ) (hn : 1 ≤ n) :
    (∀ j, 1 ≤ j → j ≤ n → 1 ≤ D (t x) (z x n) j) ∧
    (∀ j, 1 ≤ j → j < n → D (t x) (z x n) (j+1) ≤ D (t x) (z x n) j) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have st := step x hx 1 le_rfl
    constructor
    · intro j ha hb
      rw [show j = 1 by omega, D, st.hzn, Nat.sub_self, st.h0, sub_zero, mul_one]
      exact le_add_of_nonneg_right (st.ht 1 le_rfl (by decide)).le
    · intro j ha hb
      omega
  | succ n hn ih =>
    have st := step x hx n hn
    exact ⟨st.one_le ih.1, st.mono_le ih.1 (fun i hi _ => hc i hi) ih.2⟩

private theorem across_rows (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (hc : ∀ i, 1 ≤ i → t x (i+1) ≤ t x i)
    (n p j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p) (hpn : p ≤ n) :
    z x n j ≤ z x n p * z x p j := by
  induction n, hpn using Nat.le_induction with
  | base => rw [(step x hx p (by omega)).hzn, one_mul]
  | succ n hn ih =>
    have st := step x hx n (by omega)
    have hp := (st.hz p (by omega) hn).1
    have hj' := (st.hz j hj (by omega)).1
    have hpp := (st.hw p (by omega) (by omega)).1
    have hrow := st.ratio_le (den_rows x hx hc n (by omega)).2
    have hr : ∀ i, j ≤ i → i ≤ n →
        z x (n+1) j / z x n j ≤ z x (n+1) i / z x n i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi hrec =>
        intro hle
        exact (hrec (by omega)).trans (hrow i (by omega) (by omega))
    have cross := hr p hjp hn
    rw [div_le_div_iff₀ hj' hp] at cross
    apply le_of_mul_le_mul_right _ hp
    linarith only [cross, mul_le_mul_of_nonneg_left ih hpp.le]

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
    secondFrozen (p-1) (j-1) * secondFrozen (n-1) (p-1) * secondFrozen n j ≥
    secondFrozen p j * secondFrozen n p * secondFrozen (n-1) (j-1)
  rw [secondFrozen_eq]
  intro n p j hj hjp hpn
  by_cases h1 : j = 1
  · subst j
    by_cases h2 : n = 1
    · subst n
      rw [show p = 1 by omega]
      simp [Nat.stirlingSecond_self]
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n-2, by omega⟩
    rw [hm, Nat.sub_self, Nat.stirlingSecond_succ_zero, mul_zero]
    exact Nat.zero_le _
  have mono : ∀ i, 1 ≤ i → t idSeq (i+1) ≤ t idSeq i := by
    intro i hi
    unfold t
    rw [div_le_div_iff₀ (idPos _ (by omega)) (idPos _ hi)]
    simpa only [Nat.add_sub_cancel, pow_two, mul_comm] using idConcave (i+1) (by omega)
  have bound := across_rows idSeq idPos mono (n-1) (p-1) (j-1)
    (by omega) (by omega) (by omega)
  unfold z at bound
  rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel (show 1 ≤ p by omega)] at bound
  have a := hpos idSeq idPos (j-1) (n-1-(j-1)) (by omega)
  have b := hpos idSeq idPos (j-1) (p-1-(j-1)) (by omega)
  have c := hpos idSeq idPos (p-1) (n-1-(p-1)) (by omega)
  have d := hpos idSeq idPos j (n-1-(j-1)) hj
  have e := hpos idSeq idPos j (p-1-(j-1)) hj
  have f := hpos idSeq idPos p (n-1-(p-1)) (by omega)
  field_simp at bound
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  rw [second_eq_h p j hjp, second_eq_h n p hpn, second_eq_h n j (by omega),
    second_eq_h (p-1) (j-1) (by omega), second_eq_h (n-1) (j-1) (by omega),
    second_eq_h (n-1) (p-1) (by omega)]
  rw [show n-1-(j-1)=n-j by omega, show n-1-(p-1)=n-p by omega,
    show p-1-(j-1)=p-j by omega] at bound ⊢
  linarith only [bound]
