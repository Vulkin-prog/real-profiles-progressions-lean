module

public import RealProfiles.Triangle

/-! # Lipschitz bounds for the signed and unsigned correlation distances -/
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
omit [CompactSpace K] in
theorem corr_upper (hf : profile f) (t : K) : |corr μ f f t| ≤ energy μ f := by
  have hi := hf.sq.int (m:=μ)
  have hj := (hf.sq.shift t).int (m:=μ)
  have hk := (hf.mul (hf.shift t)).int (m:=μ)
  have H := integral_mono ((hk.abs).const_mul 2) (hi.add hj) (fun x => by
    simp only [Pi.add_apply,abs_mul]
    nlinarith [sq_nonneg (|f x|-|f (x+t)|), sq_abs (f x), sq_abs (f (x+t))])
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hi hj, integral_add_right_eq_self (fun x => f x ^2) t] at H
  unfold corr energy
  apply abs_integral_le_integral_abs.trans
  linarith

omit [CompactSpace K] in
theorem corr_lower (hf : profile f) (t : K) :
    2*|∫ x, f x ∂μ|-1 ≤ corr μ f f t := by
  obtain ⟨a,ha,h⟩ := choose_spin (∫ x, f x ∂μ)
  have hi : profile (fun _ : K => a) := ⟨measurable_const, fun _ => ha.le⟩
  have H := corr_triangle (μ:=μ) hf hi hf 0 t
  unfold corr at H ⊢
  rw [zero_add, integral_mul_const, integral_const_mul,
    integral_add_right_eq_self, mul_comm _ a, h] at H
  linarith

theorem corr_profile (hf : profile f) : profile (corr μ f f) :=
  ⟨(corr_continuous hf hf).measurable, corr_unit hf hf⟩

omit [CompactSpace K] in
theorem signed_triangle (hf : profile f) (s t : K) :
    1 - corr μ f f (s+t) ≤ (1-corr μ f f s)+(1-corr μ f f t) := by
  linarith [corr_triangle (μ:=μ) hf hf hf s t]

omit [CompactSpace K] in
theorem absolute_triangle (hf : profile f) (s t : K) :
    1 - |corr μ f f (s+t)| ≤ (1-|corr μ f f s|)+(1-|corr μ f f t|) := by
  linarith [corr_abs_triangle (μ:=μ) hf hf hf s t]

end
end RealProfiles
end
