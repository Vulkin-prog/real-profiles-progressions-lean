module

public import RealProfiles.Eight
public import RealProfiles.Mean
public import Mathlib.MeasureTheory.Function.Floor

/-! # Semicircle signs along arbitrary real phases -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


theorem semi_unit (x : ℝ) : |semi x| = 1 := by simp [semi,abs_zpow]

theorem semi_period (x : ℝ) (k : ℤ) : semi (x+k) = semi x := by
  unfold semi
  rw [show 2*(x+k) = 2*x+↑(2*k) by push_cast;ring, Int.floor_add_intCast, zpow_add₀ (by norm_num),
    zpow_mul, zpow_two]
  simp

theorem semi_increment {x y : ℝ} (k : ℤ) (h : ⌊2*y⌋ = ⌊2*x⌋+k) :
    semi x*semi y = (-1:ℝ)^k := by
  unfold semi
  rw [← zpow_add₀ (by norm_num), h, show ⌊2*x⌋+(⌊2*x⌋+k) = 2*⌊2*x⌋+k by ring,
    zpow_add₀ (by norm_num), zpow_mul, zpow_two]
  simp

theorem nearest_increment (a θ : ℝ) (k : ℤ) (hl : -1/2 ≤ θ-k) (hr : θ-k ≤ 1/2) :
    ⌊a+θ⌋ = ⌊a⌋+k ∨ ⌊a+θ+θ⌋ = ⌊a+θ⌋+k := by
  let b := a+(θ-k)
  let c := b+(θ-k)
  have e₁ : ⌊a+θ⌋ = ⌊b⌋+k := by
    rw [← Int.floor_add_intCast, show b+↑k = a+θ by unfold b;ring]
  have e₂ : ⌊a+θ+θ⌋ = ⌊c⌋+(2*k) := by
    rw [← Int.floor_add_intCast, show c+↑(2*k) = a+θ+θ by unfold c b;push_cast;ring]
  rcases le_total 0 (θ-k) with h|h
  · have hu := Int.floor_mono (show a ≤ b by unfold b;linarith)
    have hv := Int.floor_mono (show b ≤ c by unfold c;linarith)
    have hw := Int.floor_mono (show c ≤ a+1 by unfold c b;linarith)
    rw [Int.floor_add_one] at hw
    omega
  · have hu := Int.floor_mono (show b ≤ a by unfold b;linarith)
    have hv := Int.floor_mono (show c ≤ b by unfold c;linarith)
    have hw := Int.floor_mono (show a ≤ c+1 by unfold c b;linarith)
    rw [Int.floor_add_one] at hw
    omega

theorem half_edges (θ : ℝ) : ∃ u : ℝ, |u| = 1 ∧ ∀ x,
    semi x * semi (x+θ) = u ∨ semi (x+θ) * semi (x+θ+θ) = u := by
  let k := ⌊2*θ+1/2⌋
  refine ⟨(-1)^k, by simp [abs_zpow], fun x => ?_⟩
  have h := nearest_increment (2*x) (2*θ) k
    (by unfold k; linarith [Int.floor_le (2*θ+1/2)])
    (by unfold k; linarith [Int.lt_floor_add_one (2*θ+1/2)])
  rcases h with h|h
  · left; exact semi_increment k (by rw [mul_add];exact h)
  · right; exact semi_increment k (by simp only [mul_add];exact h)

end
end RealProfiles
end
