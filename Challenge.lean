module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Sharp cubic uniformity and quantitative concentration of real profiles

The independent statement file uses Mathlib only.
-/

open MeasureTheory Finset Real Filter
open scoped Classical Topology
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

/-- Haar correlation with additive shift. -/
def corr {K : Type} [MeasurableSpace K] [AddCommGroup K]
    (μ : Measure K) (f g : K → ℝ) (t : K) :=
  ∫ x, f x * g (x+t) ∂μ

/-- Closed sublevel mass. -/
def ballMass {K : Type} [MeasurableSpace K] (μ : Measure K) (D : K → ℝ) (s : ℝ) :=
  μ.real {x | D x ≤ s}

/-- Moment of the distance to the upper edge on the indicated sublevel. -/
def cap {K : Type} [MeasurableSpace K] (μ : Measure K) (D : K → ℝ) (n : ℕ) (s : ℝ) :=
  ∫ x, max (s-D x) 0 ^ n ∂μ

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

/-- Eighth power of U³ in the compact abelian model. -/
def U3 {K : Type} [AddCommGroup K] [MeasurableSpace K] (μ : Measure K) (f : K → ℝ) :=
  ∫ t, U2 μ (fold t f) ∂μ

/-- Deficit in the fourth power relative to the sharp mean-sensitive value. -/
def loss {K : Type} [AddCommGroup K] [MeasurableSpace K] (μ : Measure K) (f : K → ℝ) :=
  envelope (∫ x, f x ∂μ) - U2 μ f

/-- Two-point correlation. -/
def lag {X : Type} [MeasurableSpace X] (ν : Measure X) (T : X → X) (A : X → ℝ) :=
  ∫ x, A x*A (T x) ∂ν

/-- Product at consecutive times, without conjugation for real profiles. -/
def stepPair {X : Type} (T : X → X) (F : X → ℝ) := fun x => F x*F (T x)

/-- Integral characterisation of projection to a probability factor. -/
def projects {K X : Type} [MeasurableSpace K] [MeasurableSpace X]
    (ν : Measure X) (μ : Measure K) (ψ : X → K) (A : X → ℝ) (f : K → ℝ) :=
  ∀ g, profile g → (∫ x, A x * g (ψ x) ∂ν) = ∫ y, f y * g y ∂μ

/-- A pair of adjacent signs with product u occurs in every three consecutive signs. -/
def covers {X : Type} [MeasurableSpace X] (ν : Measure X) (T : X → X) (S : X → ℝ) (u : ℝ) :=
  ∀ᵐ x ∂ν, S x * S (T x) = u ∨ S (T x) * S (T (T x)) = u

/-- A step sign on forty cyclic sectors. -/
def witness (n : ℕ) : ℤ :=
  if n%40 ∈ ({8,12,14,15,17,20,22,23,24,26,27,30,31,36,37,38,39} : Finset ℕ) then -1 else 1

/-- Cesàro average of the first N positive shifts. -/
def av (f : ℕ → ℝ) (N : ℕ) := (∑ i ∈ range N, f (i+1)) / N

/-- The spectral theorem input on the orthogonal complement of the
rotation factor, stated as the existence of an atomless residual measure. -/
def hasSpectrum {K X : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableSpace X]
    (ν : Measure X) (μ : Measure K) (T : X → X) (t : K) (A : X → ℝ) (f : K → ℝ) :=
  ∃ σ : Measure Circle, IsFiniteMeasure σ ∧ (∀ z, σ {z} = 0) ∧ ∀ i : ℕ,
    ((lag ν (T^[i]) A-corr μ f f (i • t) : ℝ) : ℂ) = ∫ z : Circle, (z:ℂ)^i ∂σ

/-- The literal iterated limit in the real Host–Kra recursion for U³
to the eighth power, using only positive indices. -/
def hasCubicMean {X : Type} [MeasurableSpace X] (ν : Measure X)
    (T : X → X) (F : X → ℝ) (L : ℝ) :=
  ∃ b : ℕ → ℝ, (∀ i, Tendsto (av (fun j =>
      (lag ν (T^[j]) (stepPair (T^[i]) F))^2)) atTop (𝓝 (b i))) ∧
    Tendsto (av b) atTop (𝓝 L)

/-- The average value of a continuous real function is attained. -/
theorem Results.hits_average {K : Type} [AddCommGroup K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {q : K → ℝ} (hq : Continuous q) : ∃ x, q x = ∫ u, q u ∂μ := by sorry

/-- There is a shift for which the two membership tests are independent. -/
theorem Results.mean_overlap {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B : Set K} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ t : K, μ.real (A ∩ (fun x => x+t) ⁻¹' B) = μ.real A * μ.real B := by sorry

/-- If S covers A+B, the second set can be replaced by a set of mass μ(A)μ(B)
while keeping the combined mass and the cover. -/
theorem Results.transform {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B S : Set K} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) :
    ∃ C D : Set K, MeasurableSet C ∧ MeasurableSet D ∧
      μ.real C + μ.real D = μ.real A + μ.real B ∧ μ.real D = μ.real A * μ.real B ∧
      ∀ x ∈ C, ∀ y ∈ D, x+y ∈ S := by sorry

/-- Finite iteration of the sumset transformation with a geometric remainder. -/
theorem Results.iterated_cover {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B S : Set K} (hS : MeasurableSet S)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) (n : ℕ) :
    μ.real A + μ.real B ≤ μ.real S + μ.real S ^ n * μ.real B := by sorry

/-- Connected Kneser inequality for positive Borel summands. The cover S
may be any Borel set, avoiding any measurability hypothesis on A+B. -/
theorem Results.kneser_cover {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B S : Set K} (hS : MeasurableSet S) (hs : μ.real S < 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) :
    μ.real A + μ.real B ≤ μ.real S := by sorry

/-- Prefix estimate when the ball has positive-measure complement. -/
theorem Results.ball_growth {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {D : K → ℝ} {v : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (ht : ∀ x y, D (x+y) ≤ D x+D y)
    (hv : 0 ≤ v) (hb : ballMass μ D v < 1) :
    2 * cap μ D 1 v ≤ v * ballMass μ D v := by sorry

/-- A linear lower support of slope 2F(v)/v suffices. The right endpoint
itself never needs to have such a support. -/
theorem Results.quadratic_growth {F : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (H : ∀ v, s ≤ v → v < t → ∀ w, v ≤ w → w ≤ t → (2*w-v)*F v ≤ v * F w) :
    t^2 * F s ≤ s^2 * F t := by sorry

/-- A quadratic bound on the first cap propagates with a gain of one
power at each integration. -/
theorem Results.cap_scale {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s t v : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 t) {n : ℕ} (hn : 1 ≤ n) :
    cap μ D n (s*v) ≤ s^(n+1) * cap μ D n v := by sorry

/-- Loss in the consecutive moment ratio from an initial interval of missing mass. -/
theorem Results.cap_gap {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s t : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (ht : 0 ≤ t) (hs : s ∈ Set.Icc 0 1) (hsd : ∀ x, s*t ≤ D x) {n : ℕ} (hn : 1 ≤ n) :
    cap μ D (n+1) t / (n+1:ℝ) ≤
      t * ((1-s^(n+2)) / (n+2:ℝ) * cap μ D n t) := by sorry

/-- The signed version has the full required range even when a ball fills the group. -/
theorem Results.signed_growth {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f)
    (v : ℝ) (hv : 0 ≤ v) (hu : v < 2*(1-|∫ x, f x ∂μ|)) :
    2 * cap μ (fun t => 1-corr μ f f t) 1 v ≤ v * ballMass μ (fun t => 1-corr μ f f t) v := by sorry

/-- Prefix estimate for the unsigned distance. -/
theorem Results.absolute_growth {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (v : ℝ) (hv : 0 ≤ v) (hu : v < 1) :
    2 * cap μ (fun t => 1-|corr μ f f t|) 1 v ≤ v * ballMass μ (fun t => 1-|corr μ f f t|) v := by sorry

/-- Continuity in the shift, even for discontinuous Borel profiles. -/
theorem Results.corr_continuous {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : K → ℝ} (hf : profile f) (hg : profile g) :
    Continuous (corr μ f g) := by sorry

/-- Three different observables and two successive shifts. -/
theorem Results.corr_triangle {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : K → ℝ} {k : K → ℝ} (hf : profile f) (hg : profile g) (hk : profile k)
    (s t : K) : corr μ f g s + corr μ g k t ≤ 1 + corr μ f k (s+t) := by sorry

/-- Triangle inequality for one minus absolute correlation. -/
theorem Results.corr_abs_triangle {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : K → ℝ} {k : K → ℝ} (hf : profile f) (hg : profile g) (hk : profile k)
    (s t : K) : |corr μ f g s| + |corr μ g k t| ≤ 1 + |corr μ f k (s+t)| := by sorry

/-- The sharp real fourth power bound with an additional cubic remainder.
No ordering by symmetric rearrangement is used. -/
theorem Results.sharp_U2 {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) :
    U2 μ f + (1-energy μ f)^3/6 ≤ envelope (∫ x, f x ∂μ) := by sorry

/-- The mean-sensitive bound of Lemma 2.3 on the Kronecker factor. -/
theorem Results.mean_U2 {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) : U2 μ f ≤ envelope (∫ x, f x ∂μ) := by sorry

/-- Upper tails with the power p in place of the square in Lemma 2.2. -/
theorem Results.upper_tails {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) {p : ℕ} (hp : 1 ≤ p) :
    (∫ t, max (|corr μ f f t|-a) 0 ^ p ∂μ) ≤
      (1-a)^(p+1) * ∫ t, |corr μ f f t|^p ∂μ := by sorry

/-- Moment ratios have a strict penalty whenever the profile loses energy. -/
theorem Results.absolute_moments {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    (∫ t, |corr μ f f t|^(p+1) ∂μ) / (p+1:ℝ) ≤
      (1-(1-energy μ f)^(p+2))/(p+2:ℝ) * ∫ t, |corr μ f f t|^p ∂μ := by sorry

/-- Third absolute moment with an explicit energy penalty. -/
theorem Results.absolute_third {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) :
    (∫ t, |corr μ f f t|^3 ∂μ) ≤ 3/4*(1-(1-energy μ f)^4)*U2 μ f := by sorry

/-- Eighth power on the compact model, with a cubic penalty for lost derivative
energy and a fourth-order penalty weighted by the horizontal fourth moment. -/
theorem Results.sharp_U3 {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) :
    U3 μ f + (1-(energy μ f)^2)^3/6 + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 := by sorry

/-- The numerical assertion of Theorem 2.1 on the compact model. -/
theorem Results.third_bound {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) : U3 μ f ≤ 1/3 := by sorry

/-- Equality at one third forces full energy in the compact model. -/
theorem Results.energy_eq {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (he : U3 μ f = 1/3) : energy μ f = 1 := by sorry

/-- Prefix control at every level, linear in the deficit. -/
theorem Results.prefix_law {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) {s : ℝ} (hs : 0 ≤ s)
    (ht : s ≤ 2*(1-|∫ x, f x ∂μ|)) :
    s^3 ≤ 6 * loss μ f + 4*s*cap μ (fun t => 1-corr μ f f t) 1 s := by sorry

/-- A short proof of the exact signed correlation law at every positive scale.
Here the moment at a threshold s is s²/4. -/
theorem Results.exact_law {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : loss μ f = 0) {s : ℝ} (hs : 0 < s)
    (ht : s ≤ 2*(1-|∫ x, f x ∂μ|)) :
    cap μ (fun t => 1-corr μ f f t) 1 s = s^2/4 := by sorry

/-- The doubling defect is nonnegative for every real profile. -/
theorem Results.doubling_nonneg {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (x : K) : 0 ≤ doubling μ f x := by sorry

/-- Translation costs at most four times the signed distance. -/
theorem Results.doubling_slope {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (t v : K) :
    doubling μ f t - 4*(1-corr μ f f v) ≤ doubling μ f (t+v) := by sorry

/-- A point with doubling defect at least 4s costs at least four times
the first signed cap at s, after integration over all translates. -/
theorem Results.doubling_cost {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (t : K) {s : ℝ} (hs : 4*s ≤ doubling μ f t) :
    4*cap μ (fun u => 1-corr μ f f u) 1 s ≤ ∫ u, doubling μ f u ∂μ := by sorry

/-- Pointwise control at every step. -/
theorem Results.uniform_doubling {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] [DivisibleBy K ℤ] (hf : profile f) (ha : |∫ x, f x ∂μ| ≤ 1/2) (t : K) :
    doubling μ f t ^ 3 ≤ 576*loss μ f + 96*(∫ x, f x ∂μ)^2 := by sorry

/-- A step, its double and its quadruple cannot all have small correlations
if the projected derivative is close to extremal. The two premises on the
longer steps allow projection error and losses from intermediate squares. -/
theorem Results.derivative_gap {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] [DivisibleBy K ℤ] (hf : profile f) (t : K) {m₂ m₄ : ℝ}
    (h₂ : |corr μ f f t| ≤ |m₂| + (1-energy μ f))
    (h₄ : -1-2*corr μ f f (t+t) - 2*(1-energy μ f) ≤ m₄) :
    1/25000 ≤ loss μ f + (∫ x, f x ∂μ)^2 + m₂^2 + m₄^2 := by sorry

/-- Projected correlation differs from the true lag by at most the missing energy. -/
theorem Results.projected_correlation {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {A : X → ℝ} {ψ : X → K} {t : K} (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (ha : profile A) (hf : profile f)
    (h : projects ν μ ψ A f) :
    |lag ν T A - corr μ f f t| ≤ energy ν A-energy μ f := by sorry

/-- Cancelling the middle factor costs at most the energy defect of the pair. -/
theorem Results.lag_two {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} (ht : MeasurePreserving T ν ν) (hf : profile F) :
    |lag ν T (stepPair T F)-lag ν (T ∘ T) F| ≤ 1-energy ν (stepPair T F) := by sorry

/-- The four-step estimate retains the sign of the pair correlation. -/
theorem Results.lag_four {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} (ht : MeasurePreserving T ν ν) (hf : profile F) :
    -1-2*lag ν (T ∘ T) (stepPair T F) ≤ lag ν ((T ∘ T) ∘ (T ∘ T)) F := by sorry

/-- Explicit one-step obstruction. The factor may be any compact connected
abelian rotation factor with surjective integer multiplications. -/
theorem Results.obstruction {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} {t : K} [PreconnectedSpace K] [DivisibleBy K ℤ] (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ (stepPair T F) f) :
    1/25000 ≤ envelope (lag ν T F) - U2 μ f + (lag ν T F)^2 +
      (lag ν (T ∘ T) F)^2 + (lag ν ((T ∘ T) ∘ (T ∘ T)) F)^2 := by sorry

/-- If the middle edge has the opposite orientation, both outside edges
must have the preferred one. This dichotomy gives the constant eight. -/
theorem Results.local_four  {a b c d e p q r s u : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (hor : q*r = u ∨ p*q = u ∧ r*s = u) :
    1-u*(a*c+2*(b*d)+c*e)-a*e ≤
      2*((1-p*(a*b))+(1-q*(b*c))+(1-r*(c*d))+(1-s*(d*e))) := by sorry

/-- A preferred orientation occurs among every two consecutive edges. -/
theorem Results.half_edges  (θ : ℝ) : ∃ u : ℝ, |u| = 1 ∧ ∀ x,
    semi x * semi (x+θ) = u ∨ semi (x+θ) * semi (x+θ+θ) = u := by sorry

/-- The arithmetic constraint on the angular lift gives the two-edge condition almost everywhere. -/
theorem Results.semi_covers {X : Type} [MeasurableSpace X] {ν : Measure X} {T : X → X} {φ : X → ℝ} {θ : ℝ} (ht : MeasurePreserving T ν ν)
    (h : ∀ᵐ x ∂ν, ∃ k : ℤ, φ (T x) = φ x+θ+k) :
    ∃ u, |u| = 1 ∧ covers ν T (semi ∘ φ) u := by sorry

/-- Integrated four-step inequality for any measurable sign with the preferred-edge property. -/
theorem Results.eight_steps {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {S : X → ℝ} {u : ℝ} (ht : MeasurePreserving T ν ν)
    (hf : profile F) (hs : profile S) (hu : |u| ≤ 1) (ho : covers ν T S u) :
    1-4*u*lag ν (T ∘ T) F-lag ν ((T ∘ T) ∘ T ∘ T) F ≤
      8*∫ x, 1-S x*(F x*F (T x)) ∂ν := by sorry

/-- Lemma 2.4 with the same constant eight for all bounded real observables.
The last correlation can be used with its sign. -/
theorem Results.eight_bound {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {φ : X → ℝ} {θ : ℝ} (ht : MeasurePreserving T ν ν)
    (hf : profile F) (hm : Measurable φ)
    (h : ∀ᵐ x ∂ν, ∃ k : ℤ, φ (T x) = φ x+θ+k) :
    1-4*|lag ν (T ∘ T) F|-lag ν ((T ∘ T) ∘ T ∘ T) F ≤
      8*∫ x, |F x*F (T x)-semi (φ x)| ∂ν := by sorry

/-- S is the half-circle sign at double frequency. Rotation by four sectors
has two errors, zero lag-two sum and lag-four sum eight. -/
theorem Results.witness_sums  :
    (∑ i ∈ range 40, |witness i*witness (i+4) - (-1:ℤ)^(i/10)|) = 4 ∧
    (∑ i ∈ range 40, witness i*witness (i+8)) = 0 ∧
    (∑ i ∈ range 40, witness i*witness (i+16)) = 8 := by sorry

/-- Sharpness of the coefficient on the discrete model. -/
theorem Results.witness_exact  :
    let d : ℝ := (↑(∑ i ∈ range 40, |witness i*witness (i+4) - (-1:ℤ)^(i/10)|))/40
    let m : ℕ → ℝ := fun k => (↑(∑ i ∈ range 40, witness i*witness (i+k)))/40
    0 < d ∧ 8*d = 1-4*|m 8|-|m 16| := by sorry

/-- Dense rotations sample Haar measure on every bounded continuous real test. -/
theorem Results.orbit_mean {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {t : K} (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) :
    Tendsto (av (fun i => f (i • t))) atTop (𝓝 (∫ x, f x ∂μ)) := by sorry

/-- A finite atomless measure on the circle with real Fourier coefficients
has zero Cesàro mean square. No decay of individual coefficients is required. -/
theorem Results.wiener {σ : Measure Circle} [IsFiniteMeasure σ] (hs : ∀ z, σ {z} = 0) {r : ℕ → ℝ}
    (hr : ∀ i, (r i:ℂ) = ∫ z : Circle, (z:ℂ)^i ∂σ) :
    Tendsto (av (fun i => (r i)^2)) atTop (𝓝 0) := by sorry

/-- Dense rotation and mean-square approximation suffice for the first three absolute moments on every positive stride. -/
theorem Results.powers {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {t : K} [DivisibleBy K ℤ] (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hz : Tendsto (av (fun i => (a i-f (i • t))^2)) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) {p : ℕ} (hp : p ≤ 3) :
    Tendsto (av (fun i => |a (k*i)|^p)) atTop (𝓝 (∫ x, |f x|^p ∂μ)) := by sorry

/-- The elementary limit argument, separated from the spectral theorem. -/
theorem Results.passage  {a b : ℕ → ℝ} {L e w r : ℝ}
    (hr : r ∈ Set.Icc 0 1) (he : 0 ≤ e)
    (hw : w ≤ 3/4*(1-r)*e)
    (hc : ∀ i, b i ≤ envelope (a i))
    (hd : ∀ i, 1/25000 ≤ envelope (a i)-b i+(a i)^2+(a (2*i))^2+(a (4*i))^2)
    (h₂ : ∀ k : ℕ, 0 < k → Tendsto (av (fun i => (a (k*i))^2)) atTop (𝓝 e))
    (h₃ : Tendsto (av (fun i => |a i|^3)) atTop (𝓝 w))
    (hL : Tendsto (av b) atTop (𝓝 L)) :
    L + 2*r*e ≤ 1/3 ∧ 1/25000 ≤ 1/3-L+3*e ∧ r ≤ 62500*(1/3-L) := by sorry

/-- With a dense rotation and the mean-square spectral remainder, the
Kronecker concentration has an explicit modulus. The limit L is the
eighth power computed from the projected derivatives. -/
theorem Results.horizontal {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} {t : K} [PreconnectedSpace K] [DivisibleBy K ℤ] {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hw : Tendsto (av (fun i => (lag ν (T^[i]) F-corr μ f f (i • t))^2)) atTop (𝓝 0))
    (hL : Tendsto (av (fun i => U2 μ (G i))) atTop (𝓝 L)) :
    L + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 ∧
    1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) ∧
    L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ) := by sorry

/-- A small third-moment deficit controls all truncated second moments. -/
theorem Results.second_prefix {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < 1 → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 1) :
    4 * cap μ D 3 1 + 3*s^4 * cap μ D 2 1 ≤
      3*cap μ D 2 1 + 3*s*cap μ D 2 s := by sorry

/-- A lower Taylor estimate for the truncated second moment, including boundary atoms. -/
theorem Results.cap_step {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    cap μ D 2 s + 2*h*cap μ D 1 s + h^2*ballMass μ D s ≤ cap μ D 2 (s+h) := by sorry

/-- The second primitive controls the error of the closed-ball mass at an interior radius. -/
theorem Results.local_control {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < 1 → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    {δ : ℝ} (he : 2*cap μ D 2 1 - 8/3 * cap μ D 3 1 ≤ δ)
    (hs : 0 < s) {h : ℝ} (hh : 0 < h) (hy : h ≤ s) (ht : s+h ≤ 1) :
    s*h^2 * |ballMass μ D s - 3*s*cap μ D 2 1| ≤ s*h^3*cap μ D 2 1 + 2*δ := by sorry

/-- Interior distribution control. The left side measures the error from a
mixture of a point mass at zero and a uniform law of weight three times U2. -/
theorem Results.law_error {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) {L : ℝ}
    (he : L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ))
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (hy : h ≤ s) (ht : s+h ≤ 1) :
    s*h^2 * |μ.real {x | 1-s ≤ |corr μ f f x|} - 3*s*U2 μ f| ≤
      s*h^3*U2 μ f+2*(1/3-L) := by sorry

/-- At the extremal envelope, the mixture law is exact on every interior tail. -/
theorem Results.law_exact {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (he : (1:ℝ)/3 ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ))
    {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    μ.real {x | 1-s ≤ |corr μ f f x|} = 3*s*U2 μ f := by sorry

/-- Unit energy of a bounded real profile forces it to be sign-valued almost everywhere. -/
theorem Results.sign_ae {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (he : energy μ f = 1) :
    ∀ᵐ y ∂μ, |f y| = 1 := by sorry

/-- The integrated squared distance to a projection equals the loss of energy. -/
theorem Results.square_error {K X : Type} [MeasurableSpace K] [MeasurableSpace X] {μ : Measure K} {ν : Measure X} [IsProbabilityMeasure ν] {ψ : X → K} {F : X → ℝ} {f : K → ℝ} (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) :
    Integrable (fun x => (F x-f (ψ x))^2) ν ∧
    (∫ x, (F x-f (ψ x))^2 ∂ν) = energy ν F - energy μ f := by sorry

/-- The fourth power in the second recursion equals the fourth power on the
factor. This includes a cubic penalty in Lemma 2.3. -/
theorem Results.second_recursion {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} [PreconnectedSpace K] [DivisibleBy K ℤ] {t : K}
    (ht : MeasurePreserving T ν ν) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f) :
    Tendsto (av (fun i => (lag ν (T^[i]) F)^2)) atTop (𝓝 (U2 μ f)) ∧
    U2 μ f + (1-energy μ f)^3/6 ≤ envelope (∫ x, F x ∂ν) := by sorry

/-- Equality at the second envelope already forces the original profile
to be exactly the lift of a sign. -/
theorem Results.second_sign {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {F : X → ℝ} {ψ : X → K} [PreconnectedSpace K] (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) (he : U2 μ f = envelope (∫ x, F x ∂ν)) :
    (∀ᵐ y ∂μ, |f y| = 1) ∧ (∀ᵐ x ∂ν, F x = f (ψ x)) := by sorry

/-- Numerical bound and quantitative concentration in the Host–Kra
normalisation. Assumptions on the factor and the spectrum are explicit. -/
theorem Results.recursive_bound {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} {t : K} [PreconnectedSpace K] [DivisibleBy K ℤ] {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f)
    (hs' : ∀ i, hasSpectrum ν μ T t (stepPair (T^[i]) F) (G i))
    (hL : hasCubicMean ν T F L) :
    L + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 ∧
    1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) ∧
    L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ) := by sorry

/-- Concentration on the rotation factor, including the vertical error
and a uniform-in-model estimate for each interior tail. -/
theorem Results.concentration {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} {t : K} [PreconnectedSpace K] [DivisibleBy K ℤ] {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f)
    (hs' : ∀ i, hasSpectrum ν μ T t (stepPair (T^[i]) F) (G i))
    (hL : hasCubicMean ν T F L) :
    L ≤ 1/3 ∧ 1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) ∧
    (∫ x, (F x-f (ψ x))^2 ∂ν)^4 ≤ 62500*(1/3-L) ∧
    ∀ s u : ℝ, 0 < s → 0 < u → u ≤ s → s+u ≤ 1 →
      s*u^2 * |μ.real {x | 1-s ≤ |corr μ f f x|} - 3*s*U2 μ f| ≤
        s*u^3*U2 μ f+2*(1/3-L) := by sorry

/-- Equality forces signs on the rotation factor, identifies the observable
with its lift, and identifies all interior tails of the autocorrelation law. -/
theorem Results.extremal {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} {t : K} [PreconnectedSpace K] [DivisibleBy K ℤ] {G : ℕ → K → ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f)
    (hs' : ∀ i, hasSpectrum ν μ T t (stepPair (T^[i]) F) (G i))
    (hL : hasCubicMean ν T F (1/3)) :
    (∀ᵐ y ∂μ, |f y| = 1) ∧ (∀ᵐ x ∂ν, F x = f (ψ x)) ∧
    1/75000 ≤ U2 μ f ∧ ∀ s : ℝ, 0 < s → s < 1 →
      μ.real {x | 1-s ≤ |corr μ f f x|} = 3*s*U2 μ f := by sorry

/-- The sharp normalized coefficient follows from the balanced, almost
balanced and one pure shift. This is a statement for every linear test. -/
theorem Results.design {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    (hf : ∀ k : ℕ, 0 < k → 2*k ≤ r → 0 ≤ L (shiftType k k))
    (hg : ∀ k : ℕ, 0 < k → 2*k+1 ≤ r → 0 ≤ L (shiftType (k+1) k))
    (hu : 0 ≤ L (shiftType m 0)) :
    removed r m * L (fun _ => 1) ≤ L (fun y => baseShift y^r) := by sorry

/-- The coefficient in design cannot be increased even if every type of
nontrivial shift is permitted. -/
theorem Results.design_optimal {r m : ℕ} (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1) (a : ℝ) :
    a ≤ removed r m ↔ ∀ P : (ℝ → ℝ) →ₗ[ℝ] ℝ, P (fun _ => 1) = 1 →
      (∀ i j : ℕ, 0 < i+j → i+j ≤ r → 0 ≤ P (shiftType i j)) →
      a ≤ P (fun y => baseShift y^r) := by sorry

/-- The functional giving the converse has nonnegative Bernstein weights,
so the converse is valid for tests with arbitrary nonnegative level masses. -/
theorem Results.dual_weights {r m : ℕ} (hr : r ≤ m+1) (s : ℕ) (hs : s ≤ r) :
    0 ≤ endpoint m (fun y => (5*(1-y)/8)^s * (baseShift y)^(r-s)) := by sorry

/-- The removed coefficient lies strictly between zero and one for every positive odd index in range. -/
theorem Results.removed_range {r m : ℕ} (hm : Odd m) (hr : m ≤ r) :
    0 < removed r m ∧ removed r m < 1 := by sorry

/-- Dimension-sensitive improvement of Theorem 9.3, conditional on the
averaged finite tests. Here u is the mean and v is the second moment.
The two functional values state the total mass and the constant coefficient. -/
theorem Results.margin {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    {d u v : ℝ} (hv : u^2 ≤ v) (hd : 0 ≤ d)
    (hs : ∀ i j : ℕ, 0 < i+j → i+j ≤ r → 0 ≤ L (shiftType i j))
    (h₀ : L (fun _ => 1) = d-7/300+2/15*v)
    (h₁ : L (fun y => baseShift y^r) = d-7/300+2/15*u^2) :
    max 0 (7/300 - 2/15*u^2 + 2/15*(v-u^2)*removed r m/(1-removed r m)) ≤ d ∧
    max 0 ((9-64*u^2)/500) ≤ d := by sorry

end
end RealProfiles
end
