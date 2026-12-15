module

public import RealProfiles.CapSecond

/-! # A pointwise quantitative version of the limiting distribution -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
theorem local_control (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < 1 → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    {δ : ℝ} (he : 2*cap μ D 2 1 - 8/3 * cap μ D 3 1 ≤ δ)
    (hs : 0 < s) {h : ℝ} (hh : 0 < h) (hy : h ≤ s) (ht : s+h ≤ 1) :
    s*h^2 * |ballMass μ D s - 3*s*cap μ D 2 1| ≤ s*h^3*cap μ D 2 1 + 2*δ := by
  have h₀ : s < 1 := by linarith
  have h₁ := H s hs.le h₀
  have h₂ := cap_gap hm hd (t:=s) (fun u hu hv => H u hu (hv.trans h₀))
    hs.le (s:=0) ⟨le_rfl,zero_le_one⟩ (fun x => by simpa using hd x) (n:=1) le_rfl
  norm_num at h₂
  have h₃ := second_prefix hm hd H ⟨hs.le,h₀.le⟩
  have h₄ : cap μ D 2 (s+h) ≤ (s+h)^3 * cap μ D 2 1 := by
    simpa using cap_scale hm hd H (s:=s+h) ⟨by positivity,ht⟩
      (v:=1) ⟨zero_le_one,le_rfl⟩ (n:=2) (by decide)
  let E := s^3*cap μ D 2 1-cap μ D 2 s
  have hE : 0 ≤ E := sub_nonneg.mpr (by
    simpa using cap_scale hm hd H (s:=s) ⟨hs.le,h₀.le⟩
      (v:=1) ⟨zero_le_one,le_rfl⟩ (n:=2) (by decide))
  have hcost : 2*s*E ≤ δ := by unfold E; linarith
  have he' := mul_le_mul_of_nonneg_right hy hE
  have hstep := (cap_step hm hd s hh.le).trans h₄
  have ha : 0 ≤ cap μ D 2 1 := integral_nonneg (fun _ => sq_nonneg _)
  have hb : 0 ≤ s*h^3*cap μ D 2 1 := by positivity
  rw [← abs_of_pos (by positivity : 0 < s*h^2),← abs_mul,abs_le]
  constructor
  · have hv : 3*cap μ D 2 s ≤ s^2 * ballMass μ D s := by
      linarith [mul_le_mul_of_nonneg_left h₁ hs.le]
    have hw : h^2*E ≤ s^2*E := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hy 2) hE
    apply le_of_mul_le_mul_left _ hs
    have hw' := mul_le_mul_of_nonneg_left hcost hs.le
    have hδ : 0 ≤ δ := (by positivity : 0 ≤ 2*s*E).trans hcost
    unfold E at hw hw'
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg h),mul_nonneg hs.le hb,
      mul_nonneg hs.le hδ]
  · have hv := mul_le_mul_of_nonneg_left hstep hs.le
    have hw := mul_le_mul_of_nonneg_left h₂ hh.le
    unfold E at he' hcost
    linarith

end
end RealProfiles
end
