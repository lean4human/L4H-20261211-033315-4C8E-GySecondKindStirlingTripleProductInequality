import Gy.Rows

namespace GyH

noncomputable def idSeq (i : ℕ) : ℝ := i

theorem idPos (i : ℕ) (hi : 1 ≤ i) : 0 < idSeq i := by
  unfold idSeq
  exact_mod_cast Nat.zero_lt_of_lt hi

theorem idConcave (i : ℕ) (hi : 2 ≤ i) :
    idSeq (i-1) * idSeq (i+1) ≤ idSeq i ^ 2 := by
  unfold idSeq
  rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, Nat.cast_add, Nat.cast_one]
  linarith

theorem second_eq_h (n j : ℕ) (hj : j ≤ n) :
    (Nat.stirlingSecond n j : ℝ) = h idSeq j (n-j) := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega, Nat.stirlingSecond_zero, Nat.cast_one]
    exact (h_zero _ _).symm
  | succ n ih =>
    cases j with
    | zero => simp [h_empty]
    | succ j =>
      by_cases he : j = n
      · subst j
        simp [Nat.stirlingSecond_self, h_zero]
      rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul,
        ih (j+1) (by omega), ih j (by omega), Nat.succ_sub_succ_eq_sub]
      rw [show n-j = n-(j+1)+1 by omega, recurrence]
      unfold idSeq
      ring

def secondFrozen : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun k => if k = 0 then 1 else 0)
    (fun _ prev k => if k = 0 then 0 else k * prev k + prev (k - 1))

theorem secondFrozen_eq : secondFrozen = Nat.stirlingSecond := by
  funext n k
  induction n generalizing k with
  | zero =>
    cases k <;> simp [secondFrozen]
  | succ n ih =>
    cases k with
    | zero => simp [secondFrozen]
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ, ← ih (k+1), ← ih k]
      rfl

end GyH
