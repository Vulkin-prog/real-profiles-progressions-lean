module

public import RealProfiles.TransferMatrix

/-! # Removing the last homogeneous term -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


theorem walk_lower {r : ℕ} {Y : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (hy : ∀ k, 2*k ≤ r → 0 ≤ Y 0 k)
    (h₁ : ∀ k, 2*k+1 ≤ r → -c*g k ≤ Y 1 k)
    (hs : ∀ n k, Y (n+2) k = Y (n+1) k+2*Y n (k+1))
    (n k : ℕ) (hn : n+2*k ≤ r) : -c*walk g n k ≤ Y n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simpa [walk] using hy k (by omega)
  | one =>
    rw [walk]
    exact h₁ k (by omega)
  | more n ih jh =>
    rw [hs,walk]
    linarith [ih (k+1) (by omega),jh k (by omega)]

theorem final_step {r m : ℕ} {Y F : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (hm : 0 < m) (hr : m ≤ r) (ht : r ≤ m+1)
    (hf : ∀ k, 2*k ≤ r → 0 ≤ F 0 k)
    (hg : ∀ k, 0 < k → 2*k+1 ≤ r → 0 ≤ g k)
    (h₁ : ∀ k, F 1 k = F 0 k/6+5*g k/6)
    (hs : ∀ n k, F (n+2) k = F (n+1) k/8+3*F n k/32+25*F n (k+1)/32)
    (hc : 0 < c) (hy : ∀ k, 2*k ≤ r → 0 ≤ Y 0 k)
    (h₂ : ∀ k, 2*k+1 ≤ r → -c*g k ≤ Y 1 k)
    (hw : ∀ n k, Y (n+2) k = Y (n+1) k+2*Y n (k+1))
    (he : Y m 0 ≤ 0) : 0 ≤ F r 0 := by
  have hq := (walk_lower hy h₂ hw m 0 (by omega)).trans he
  have ha : 0 ≤ walk g m 0 := nonneg_of_mul_nonpos_right hq (neg_lt_zero.mpr hc)
  have hb : 0 ≤ walk g r 0 := by
    rcases hr.eq_or_lt with hx|hx
    · rwa [← hx]
    rw [show r=m+1 by omega]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [show j.succ+1=j+2 by rfl,walk]
    exact add_nonneg ha (mul_nonneg (by norm_num)
      (walk_nonneg j 1 (fun k hk hu => hg k (by omega) (by omega))))
  exact (mul_nonneg (weight_nonneg r) hb).trans (compare_all hf hg h₁ hs r 0 (by omega))

end
end RealProfiles
end
