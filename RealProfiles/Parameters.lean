module

public import RealProfiles.Edges

/-! # Real scalar functions for the two sharp estimates -/
open MeasureTheory
noncomputable section
namespace RealProfiles
@[expose] public section

/-- Fourth power of the real U² norm for a Haar rotation. -/
def U2 {K : Type} [AddCommGroup K] [MeasurableSpace K] (μ : Measure K) (f : K → ℝ) :=
  energy μ (corr μ f f)

/-- The sharp polynomial in the absolute mean. -/
def envelope (a : ℝ) := 1/3 - 2*a^2 + 8/3*|a|^3

/-- Failure of the triangular-wave doubling identity. -/
def doubling {K : Type} [AddCommGroup K] [MeasurableSpace K]
    (μ : Measure K) (f : K → ℝ) (x : K) :=
  1+corr μ f f (x+x)-2*|corr μ f f x|

/-- Alternating signs on half-open intervals of length one half. -/
def semi (x : ℝ) := (-1:ℝ)^⌊2*x⌋

/-- Product of the two nontrivial normalized shift factors. -/
def prodShift (y : ℝ) := ((1+y)/2)*y

/-- Average of the two nontrivial normalized shift factors. -/
def midShift (y : ℝ) := (1+3*y)/4

/-- Normalized constant after the fractional linear substitution. -/
def baseShift (y : ℝ) := (3+5*y)/8

/-- A nonzero shift of type (i,j), averaged with its double. The other
coordinates are fixed. The variable is the normalized second factor. -/
def shiftType (i j : ℕ) (y : ℝ) :=
  (((1+y)/2)^i * y^j + ((1+y)/2)^j * y^i)/2

/-- Evaluation at the two zeros of the product in the optimal proportions. -/
def endpoint (m : ℕ) (P : ℝ → ℝ) :=
  (2^m*P 0 + P (-1))/(2^m+1)

/-- Mass removed from the trivial rotation in dimension r with largest
odd integer m at most r. -/
def removed (r m : ℕ) : ℝ :=
  (2^m*(3/8:ℝ)^r + (-1/4:ℝ)^r)/(2^m+1)

end
end RealProfiles
end
