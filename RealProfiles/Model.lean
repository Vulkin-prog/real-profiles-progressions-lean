module

/- Adapted from horizontal-progression-models-lean, HorizontalModels/Model.lean, by Brice Pouly.
   Apache-2.0, commit dab4d31630439f6c668036111dc34989953dde2e. See docs/reuse.json. -/

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Real.Sqrt

/-! # Four terms of a progression under an additive Haar probability measure -/
open MeasureTheory
noncomputable section
namespace RealProfiles
@[expose] public section

/-- Borel real functions in the pointwise unit ball. -/
def profile {K : Type} [MeasurableSpace K] (a : K → ℝ) :=
  Measurable a ∧ ∀ x, |a x|≤1

/-- Translation by q reverses the sign almost everywhere. -/
def anti {K : Type} [Add K] [MeasurableSpace K] (μ : Measure K) (q : K) (a : K → ℝ) :=
  ∀ᵐ t ∂μ, a (t+q) = -a t

/-- Progression site with integer index i. -/
def site {K : Type} [AddCommGroup K] (i : ℤ) (z : K × K) := z.1+i • z.2

/-- Progression form written in even and odd pairs. -/
def Q {K : Type} [AddCommGroup K] [MeasurableSpace K] (μ : Measure K) (a b c d : K → ℝ) :=
  ∫ z, (a (site 0 z)*c (site 2 z))*(b (site 1 z)*d (site 3 z)) ∂μ.prod μ

/-- Pointwise product along the first half of a sign-reversing shift. -/
def fold {K : Type} [Add K] (r : K) (a : K → ℝ) (t : K) := a t * a (t+r)

/-- A contribution to the quarter-period identity. -/
def pair {K : Type} [AddCommGroup K] (i j : ℤ) (r : K) (a b : K → ℝ) (z : K × K) :=
  a (site i z)*b (site j z)+a (site i z+r)*b (site j z+r)

/-- Loss of absolute first moment compared with a sign function. -/
def defect {K : Type} [MeasurableSpace K] (μ : Measure K) (a : K → ℝ) :=
  1 - ∫ x, |a x| ∂μ

/-- Second moment under Haar probability. -/
def energy {K : Type} [MeasurableSpace K] (μ : Measure K) (a : K → ℝ) :=
  ∫ x, a x ^ 2 ∂μ

/-- Overlap of two pointwise deficits. -/
def weight {K : Type} [Add K] (r : K) (a : K → ℝ) (t : K) :=
  (1-|a t|)*(1-|a (t+r)|)

end
end RealProfiles
end
