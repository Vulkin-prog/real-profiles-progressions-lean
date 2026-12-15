module

public import RealProfiles.Tails

/-! # The mixture law with an explicit finite-defect error -/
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

/-- Interior distribution control. The left side measures the error from a
mixture of a point mass at zero and a uniform law of weight three times U2. -/
theorem law_error (hf : profile f) (hz : ∫ x, f x ∂μ = 0) {L : ℝ}
    (he : L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ))
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (hy : h ≤ s) (ht : s+h ≤ 1) :
    s*h^2 * |μ.real {x | 1-s ≤ |corr μ f f x|} - 3*s*U2 μ f| ≤
      s*h^3*U2 μ f+2*(1/3-L) := by
  have hc := corr_profile (μ:=μ) hf
  let D := fun x => 1-|corr μ f f x|
  have ha (n : ℕ) : cap μ D n 1 = ∫ x, |corr μ f f x|^n ∂μ := by
    simp only [cap,D,sub_sub_cancel,max_eq_left (abs_nonneg (_:ℝ))]
  have hb : 2*cap μ D 2 1-8/3*cap μ D 3 1 ≤ 1/3-L := by
    simp only [ha,sq_abs]
    unfold U2 energy at he
    linarith
  have hv := local_control (D:=D) (measurable_const.sub hc.absval.1)
    (fun x => sub_nonneg.mpr (hc.2 x)) (absolute_growth hf hz) hb hs hh hy ht
  rw [show {x | 1-s ≤ |corr μ f f x|} = {x | D x ≤ s} from
    Set.ext fun x => sub_le_comm]
  simpa only [ballMass,ha,sq_abs,U2,energy] using hv

/-- At the extremal envelope, the mixture law is exact on every interior tail. -/
theorem law_exact (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (he : (1:ℝ)/3 ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ))
    {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    μ.real {x | 1-s ≤ |corr μ f f x|} = 3*s*U2 μ f := by
  have hb : U2 μ f ≤ 1 := (energy_range (μ:=μ) (corr_profile hf)).2
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! hx
  let z := |μ.real {x | 1-s ≤ |corr μ f f x|} - 3*s*U2 μ f|
  let h := min (min s (1-s)) (z/2)
  have hh : 0 < h := lt_min (lt_min hs (by linarith)) (by unfold z;linarith)
  have hv := law_error hf hz he hs hh ((min_le_left _ _).trans (min_le_left _ _))
    (by linarith [show h ≤ 1-s from (min_le_left _ _).trans (min_le_right _ _)])
  have hw : z ≤ h := by
    apply le_of_mul_le_mul_left _ (show 0 < s*h^2 by positivity)
    unfold z
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ s*h^3 by positivity)]
  linarith [show h ≤ z/2 from min_le_right _ _,show 0 < z from hx]

end
end RealProfiles
end
