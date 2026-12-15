module

public import RealProfiles.Cesaro

/-! # A positive recurrence for selecting fifth-torsion translations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


/-- Fibonacci polynomials acting by forward shifts, with multiplicity two
on the steps of length two. Only finitely many values of g are inspected. -/
def walk (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => g k
  | n+2, k => walk g (n+1) k+2*walk g n (k+1)

theorem walk_nonneg {g : ℕ → ℝ} (n k : ℕ)
    (hg : ∀ j, k ≤ j → 2*j+1 ≤ n+2*k → 0 ≤ g j) : 0 ≤ walk g n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n with
    | 0 => simp [walk]
    | 1 => exact hg k le_rfl (by omega)
    | n+2 =>
      rw [walk]
      exact add_nonneg (ih _ (by omega) _ (fun j h₁ h₂ => hg j h₁ (by omega)))
        (mul_nonneg (by norm_num) (ih _ (by omega) _ (fun j h₁ h₂ => hg j (by omega) (by omega))))

theorem walk_inc {g : ℕ → ℝ} (n k : ℕ)
    (hg : ∀ j, k ≤ j → 2*j+1 ≤ n+1+2*k → 0 ≤ g j) :
    walk g n k ≤ walk g (n+1) k := by
  cases n with
  | zero => simpa [walk] using hg k le_rfl (by omega)
  | succ n =>
    rw [show n.succ+1 = n+2 by rfl,walk]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (walk_nonneg n (k+1)
      (fun j h₁ h₂ => hg j (by omega) (by omega))))

theorem walk_shift {g : ℕ → ℝ} (n k : ℕ)
    (hg : ∀ j, k < j → 2*j+1 ≤ n+2+2*k → 0 ≤ g j) :
    walk g (n+1) k ≤ walk g n k+2*walk g n (k+1) ∨ n = 0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    rw [show n.succ+1 = n+2 by rfl,walk]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (walk_inc n (k+1) fun j h₁ h₂ => hg j (by omega) (by omega)) (by norm_num))

end
end RealProfiles
end
