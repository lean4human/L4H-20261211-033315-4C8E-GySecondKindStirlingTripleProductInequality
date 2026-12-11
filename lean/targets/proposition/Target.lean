import Mathlib

def wishpool_target_prop : Prop :=
  let stirlingSecond : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun k => if k = 0 then 1 else 0)
      (fun _ prev k => if k = 0 then 0 else k * prev k + prev (k - 1))
  ∀ n p j : ℕ, 1 ≤ j → j ≤ p → p ≤ n →
    stirlingSecond (p - 1) (j - 1) *
        stirlingSecond (n - 1) (p - 1) * stirlingSecond n j ≥
      stirlingSecond p j * stirlingSecond n p * stirlingSecond (n - 1) (j - 1)
