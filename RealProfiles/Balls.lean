module

public import RealProfiles.Layers

/-! # Subadditivity of distance gives growth of the integrated ball mass -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
variable {f g : K → ℝ}
variable [PreconnectedSpace K]

variable {D : K → ℝ} {u v : ℝ}

theorem ball_add (hm : Measurable D) (ht : ∀ x y, D (x+y) ≤ D x+D y)
    (hv : ballMass μ D v < 1) (hu : u ∈ Set.Icc 0 v) :
    ballMass μ D u + ballMass μ D (v-u) ≤ ballMass μ D v := by
  rcases lt_or_ge 0 (ballMass μ D u) with h₁|h₁
  · rcases lt_or_ge 0 (ballMass μ D (v-u)) with h₂|h₂
    · apply kneser_cover _ hv _ _ h₁ h₂
      · intro x hx y hy
        change D x ≤ u at hx
        change D y ≤ v-u at hy
        change D (x+y) ≤ v
        linarith [ht x y]
      all_goals exact measurableSet_le hm measurable_const
    exact (add_le_of_nonpos_right h₂).trans (ball_mono hu.2)
  exact (add_le_of_nonpos_left h₁).trans (ball_mono (sub_le_self _ hu.1))

/-- Prefix estimate when the ball has positive-measure complement. -/
theorem ball_growth (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (ht : ∀ x y, D (x+y) ≤ D x+D y)
    (hv : 0 ≤ v) (hb : ballMass μ D v < 1) :
    2 * cap μ D 1 v ≤ v * ballMass μ D v := by
  have h₁ : IntervalIntegrable (ballMass μ D) volume 0 v := ball_mono.intervalIntegrable
  have q : Antitone (fun x => ballMass μ D (v-x)) :=
    fun _ _ h => ball_mono (sub_le_sub le_rfl h)
  have h₂ : IntervalIntegrable (fun x => ballMass μ D (v-x)) volume 0 v :=
    q.intervalIntegrable
  have h := intervalIntegral.integral_mono_on hv (h₁.add h₂) intervalIntegrable_const
    (fun x hx => ball_add hm ht hb hx)
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_comp_sub_left,
    sub_zero, sub_self, mass_integral hm hd hv, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, ← two_mul] at h
  exact h

end
end RealProfiles
end
