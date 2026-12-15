module

public import RealProfiles.Walk

/-! # A comparison between the two recurrences -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


/-- Scalar coefficient of the initial odd direction. -/
def oddWeight : ℕ → ℝ
  | 0 => 0
  | 1 => 5/6
  | n+2 => oddWeight (n+1)/8+3*oddWeight n/32

theorem weight_nonneg (n : ℕ) : 0 ≤ oddWeight n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oddWeight]
  | one => norm_num [oddWeight]
  | more n ih jh => rw [oddWeight];linarith

theorem weight_decay (n : ℕ) (hn : 0 < n) : oddWeight (n+1) ≤ oddWeight n := by
  have hb : oddWeight (n-1) ≤ 8*oddWeight n := by
    match n with
    | 1 => norm_num [oddWeight]
    | k+2 =>
      rw [show k+2-1=k+1 by omega,oddWeight]
      linarith [weight_nonneg k]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one] at hb
  rw [show k.succ+1=k+2 by rfl,oddWeight]
  linarith [weight_nonneg (k+1)]

theorem compare_step {g : ℕ → ℝ} (n k : ℕ)
    (hg : ∀ j, k < j → 2*j+1 ≤ n+2+2*k → 0 ≤ g j) :
    oddWeight (n+2)*walk g (n+2) k ≤ oddWeight (n+1)*walk g (n+1) k/8 +
      3*oddWeight n*walk g n k/32 + 25*oddWeight n*walk g n (k+1)/32 := by
  rcases n.eq_zero_or_pos with ha|ha
  · rw [ha]; norm_num [oddWeight,walk]; linarith
  have h₁ := (walk_shift n k hg).resolve_right ha.ne'
  have h₂ := walk_nonneg (g:=g) n (k+1) (fun j h₁ h₂ => hg j (by omega) (by omega))
  rw [oddWeight,walk]
  linarith [mul_le_mul_of_nonneg_left h₁ (weight_nonneg n),
    mul_le_mul_of_nonneg_right (weight_decay n ha) h₂, mul_nonneg (weight_nonneg n) h₂]

theorem compare_all {r : ℕ} {F : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ k, 2*k ≤ r → 0 ≤ F 0 k)
    (hg : ∀ k, 0 < k → 2*k+1 ≤ r → 0 ≤ g k)
    (h₁ : ∀ k, F 1 k = F 0 k/6+5*g k/6)
    (hs : ∀ n k, F (n+2) k = F (n+1) k/8+3*F n k/32+25*F n (k+1)/32)
    (n k : ℕ) (hn : n+2*k ≤ r) :
    oddWeight n*walk g n k ≤ F n k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simpa [oddWeight] using hf k (by omega)
  | one =>
    rw [h₁,oddWeight,walk]
    linarith [hf k (by omega)]
  | more n ih jh =>
    rw [hs]
    refine (compare_step n k (fun j h₁ h₂ => hg j (by omega) (by omega))).trans ?_
    linarith [ih k (by omega),jh k (by omega),ih (k+1) (by omega)]

end
end RealProfiles
end
