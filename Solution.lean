module

public import RealProfiles

/-! # Proofs of the advertised statements -/

open MeasureTheory Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

/-- The average value of a continuous real function is attained. -/
theorem Results.hits_average {K : Type} [AddCommGroup K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {q : K → ℝ} (hq : Continuous q) : ∃ x, q x = ∫ u, q u ∂μ :=
  RealProfiles.hits_average hq

/-- There is a shift for which the two membership tests are independent. -/
theorem Results.mean_overlap {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B : Set K} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ t : K, μ.real (A ∩ (fun x => x+t) ⁻¹' B) = μ.real A * μ.real B :=
  RealProfiles.mean_overlap hA hB

/-- If S covers A+B, the second set can be replaced by a set of mass μ(A)μ(B)
while keeping the combined mass and the cover. -/
theorem Results.transform {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B S : Set K} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) :
    ∃ C D : Set K, MeasurableSet C ∧ MeasurableSet D ∧
      μ.real C + μ.real D = μ.real A + μ.real B ∧ μ.real D = μ.real A * μ.real B ∧
      ∀ x ∈ C, ∀ y ∈ D, x+y ∈ S :=
  RealProfiles.transform hA hB h

/-- Finite iteration of the sumset transformation with a geometric remainder. -/
theorem Results.iterated_cover {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B S : Set K} (hS : MeasurableSet S)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) (n : ℕ) :
    μ.real A + μ.real B ≤ μ.real S + μ.real S ^ n * μ.real B :=
  RealProfiles.iterated_cover hS hA hB ha hb h n

/-- Connected Kneser inequality for positive Borel summands. The cover S
may be any Borel set, avoiding any measurability hypothesis on A+B. -/
theorem Results.kneser_cover {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {A B S : Set K} (hS : MeasurableSet S) (hs : μ.real S < 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) :
    μ.real A + μ.real B ≤ μ.real S :=
  RealProfiles.kneser_cover hS hs hA hB ha hb h

/-- Prefix estimate when the ball has positive-measure complement. -/
theorem Results.ball_growth {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [PreconnectedSpace K] {D : K → ℝ} {v : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (ht : ∀ x y, D (x+y) ≤ D x+D y)
    (hv : 0 ≤ v) (hb : ballMass μ D v < 1) :
    2 * cap μ D 1 v ≤ v * ballMass μ D v :=
  RealProfiles.ball_growth hm hd ht hv hb

/-- A linear lower support of slope 2F(v)/v suffices. The right endpoint
itself never needs to have such a support. -/
theorem Results.quadratic_growth {F : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (H : ∀ v, s ≤ v → v < t → ∀ w, v ≤ w → w ≤ t → (2*w-v)*F v ≤ v * F w) :
    t^2 * F s ≤ s^2 * F t :=
  RealProfiles.quadratic_growth hs ht H

/-- A quadratic bound on the first cap propagates with a gain of one
power at each integration. -/
theorem Results.cap_scale {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s t v : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 t) {n : ℕ} (hn : 1 ≤ n) :
    cap μ D n (s*v) ≤ s^(n+1) * cap μ D n v :=
  RealProfiles.cap_scale hm hd H hs hv hn

/-- Loss in the consecutive moment ratio from an initial interval of missing mass. -/
theorem Results.cap_gap {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s t : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (ht : 0 ≤ t) (hs : s ∈ Set.Icc 0 1) (hsd : ∀ x, s*t ≤ D x) {n : ℕ} (hn : 1 ≤ n) :
    cap μ D (n+1) t / (n+1:ℝ) ≤
      t * ((1-s^(n+2)) / (n+2:ℝ) * cap μ D n t) :=
  RealProfiles.cap_gap hm hd H ht hs hsd hn

/-- The signed version has the full required range even when a ball fills the group. -/
theorem Results.signed_growth {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f)
    (v : ℝ) (hv : 0 ≤ v) (hu : v < 2*(1-|∫ x, f x ∂μ|)) :
    2 * cap μ (fun t => 1-corr μ f f t) 1 v ≤ v * ballMass μ (fun t => 1-corr μ f f t) v :=
  RealProfiles.signed_growth hf v hv hu

/-- Prefix estimate for the unsigned distance. -/
theorem Results.absolute_growth {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (v : ℝ) (hv : 0 ≤ v) (hu : v < 1) :
    2 * cap μ (fun t => 1-|corr μ f f t|) 1 v ≤ v * ballMass μ (fun t => 1-|corr μ f f t|) v :=
  RealProfiles.absolute_growth hf hz v hv hu

/-- Continuity in the shift, even for discontinuous Borel profiles. -/
theorem Results.corr_continuous {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : K → ℝ} (hf : profile f) (hg : profile g) :
    Continuous (corr μ f g) :=
  RealProfiles.corr_continuous hf hg

/-- Three different observables and two successive shifts. -/
theorem Results.corr_triangle {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : K → ℝ} {k : K → ℝ} (hf : profile f) (hg : profile g) (hk : profile k)
    (s t : K) : corr μ f g s + corr μ g k t ≤ 1 + corr μ f k (s+t) :=
  RealProfiles.corr_triangle hf hg hk s t

/-- Triangle inequality for one minus absolute correlation. -/
theorem Results.corr_abs_triangle {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f g : K → ℝ} {k : K → ℝ} (hf : profile f) (hg : profile g) (hk : profile k)
    (s t : K) : |corr μ f g s| + |corr μ g k t| ≤ 1 + |corr μ f k (s+t)| :=
  RealProfiles.corr_abs_triangle hf hg hk s t

/-- The sharp real fourth power bound with an additional cubic remainder.
No ordering by symmetric rearrangement is used. -/
theorem Results.sharp_U2 {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) :
    U2 μ f + (1-energy μ f)^3/6 ≤ envelope (∫ x, f x ∂μ) :=
  RealProfiles.sharp_U2 hf

/-- The mean-sensitive bound of Lemma 2.3 on the Kronecker factor. -/
theorem Results.mean_U2 {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) : U2 μ f ≤ envelope (∫ x, f x ∂μ) :=
  RealProfiles.mean_U2 hf

/-- Upper tails with the power p in place of the square in Lemma 2.2. -/
theorem Results.upper_tails {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) {p : ℕ} (hp : 1 ≤ p) :
    (∫ t, max (|corr μ f f t|-a) 0 ^ p ∂μ) ≤
      (1-a)^(p+1) * ∫ t, |corr μ f f t|^p ∂μ :=
  RealProfiles.upper_tails hf hz ha hp

/-- Moment ratios have a strict penalty whenever the profile loses energy. -/
theorem Results.absolute_moments {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    (∫ t, |corr μ f f t|^(p+1) ∂μ) / (p+1:ℝ) ≤
      (1-(1-energy μ f)^(p+2))/(p+2:ℝ) * ∫ t, |corr μ f f t|^p ∂μ :=
  RealProfiles.absolute_moments hf hz hp

/-- Third absolute moment with an explicit energy penalty. -/
theorem Results.absolute_third {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) :
    (∫ t, |corr μ f f t|^3 ∂μ) ≤ 3/4*(1-(1-energy μ f)^4)*U2 μ f :=
  RealProfiles.absolute_third hf hz

/-- Eighth power on the compact model, with a cubic penalty for lost derivative
energy and a fourth-order penalty weighted by the horizontal fourth moment. -/
theorem Results.sharp_U3 {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) :
    U3 μ f + (1-(energy μ f)^2)^3/6 + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 :=
  RealProfiles.sharp_U3 hf hz

/-- The numerical assertion of Theorem 2.1 on the compact model. -/
theorem Results.third_bound {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) : U3 μ f ≤ 1/3 :=
  RealProfiles.third_bound hf hz

/-- Equality at one third forces full energy in the compact model. -/
theorem Results.energy_eq {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (he : U3 μ f = 1/3) : energy μ f = 1 :=
  RealProfiles.energy_eq hf hz he

/-- Prefix control at every level, linear in the deficit. -/
theorem Results.prefix_law {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) {s : ℝ} (hs : 0 ≤ s)
    (ht : s ≤ 2*(1-|∫ x, f x ∂μ|)) :
    s^3 ≤ 6 * loss μ f + 4*s*cap μ (fun t => 1-corr μ f f t) 1 s :=
  RealProfiles.prefix_law hf hs ht

/-- A short proof of the exact signed correlation law at every positive scale.
Here the moment at a threshold s is s²/4. -/
theorem Results.exact_law {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : loss μ f = 0) {s : ℝ} (hs : 0 < s)
    (ht : s ≤ 2*(1-|∫ x, f x ∂μ|)) :
    cap μ (fun t => 1-corr μ f f t) 1 s = s^2/4 :=
  RealProfiles.exact_law hf hz hs ht

/-- The doubling defect is nonnegative for every real profile. -/
theorem Results.doubling_nonneg {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (x : K) : 0 ≤ doubling μ f x :=
  RealProfiles.doubling_nonneg hf x

/-- Translation costs at most four times the signed distance. -/
theorem Results.doubling_slope {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (t v : K) :
    doubling μ f t - 4*(1-corr μ f f v) ≤ doubling μ f (t+v) :=
  RealProfiles.doubling_slope hf t v

/-- A point with doubling defect at least 4s costs at least four times
the first signed cap at s, after integration over all translates. -/
theorem Results.doubling_cost {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (t : K) {s : ℝ} (hs : 4*s ≤ doubling μ f t) :
    4*cap μ (fun u => 1-corr μ f f u) 1 s ≤ ∫ u, doubling μ f u ∂μ :=
  RealProfiles.doubling_cost hf t hs

/-- Pointwise control at every step. -/
theorem Results.uniform_doubling {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] [DivisibleBy K ℤ] (hf : profile f) (ha : |∫ x, f x ∂μ| ≤ 1/2) (t : K) :
    doubling μ f t ^ 3 ≤ 576*loss μ f + 96*(∫ x, f x ∂μ)^2 :=
  RealProfiles.uniform_doubling hf ha t

/-- A step, its double and its quadruple cannot all have small correlations
if the projected derivative is close to extremal. The two premises on the
longer steps allow projection error and losses from intermediate squares. -/
theorem Results.derivative_gap {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] [DivisibleBy K ℤ] (hf : profile f) (t : K) {m₂ m₄ : ℝ}
    (h₂ : |corr μ f f t| ≤ |m₂| + (1-energy μ f))
    (h₄ : -1-2*corr μ f f (t+t) - 2*(1-energy μ f) ≤ m₄) :
    1/25000 ≤ loss μ f + (∫ x, f x ∂μ)^2 + m₂^2 + m₄^2 :=
  RealProfiles.derivative_gap hf t h₂ h₄

/-- Projected correlation differs from the true lag by at most the missing energy. -/
theorem Results.projected_correlation {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {A : X → ℝ} {ψ : X → K} {t : K} (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (ha : profile A) (hf : profile f)
    (h : projects ν μ ψ A f) :
    |lag ν T A - corr μ f f t| ≤ energy ν A-energy μ f :=
  RealProfiles.projected_correlation ht hp hq ha hf h

/-- Cancelling the middle factor costs at most the energy defect of the pair. -/
theorem Results.lag_two {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} (ht : MeasurePreserving T ν ν) (hf : profile F) :
    |lag ν T (stepPair T F)-lag ν (T ∘ T) F| ≤ 1-energy ν (stepPair T F) :=
  RealProfiles.lag_two ht hf

/-- The four-step estimate retains the sign of the pair correlation. -/
theorem Results.lag_four {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} (ht : MeasurePreserving T ν ν) (hf : profile F) :
    -1-2*lag ν (T ∘ T) (stepPair T F) ≤ lag ν ((T ∘ T) ∘ (T ∘ T)) F :=
  RealProfiles.lag_four ht hf

/-- Explicit one-step obstruction. The factor may be any compact connected
abelian rotation factor with surjective integer multiplications. -/
theorem Results.obstruction {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} {t : K} [PreconnectedSpace K] [DivisibleBy K ℤ] (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ (stepPair T F) f) :
    1/25000 ≤ envelope (lag ν T F) - U2 μ f + (lag ν T F)^2 +
      (lag ν (T ∘ T) F)^2 + (lag ν ((T ∘ T) ∘ (T ∘ T)) F)^2 :=
  RealProfiles.obstruction ht hp hq ha hf h

/-- If the middle edge has the opposite orientation, both outside edges
must have the preferred one. This dichotomy gives the constant eight. -/
theorem Results.local_four  {a b c d e p q r s u : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (hor : q*r = u ∨ p*q = u ∧ r*s = u) :
    1-u*(a*c+2*(b*d)+c*e)-a*e ≤
      2*((1-p*(a*b))+(1-q*(b*c))+(1-r*(c*d))+(1-s*(d*e))) :=
  RealProfiles.local_four ha hb hc hd he hp hq hr hs hu hor

/-- A preferred orientation occurs among every two consecutive edges. -/
theorem Results.half_edges  (θ : ℝ) : ∃ u : ℝ, |u| = 1 ∧ ∀ x,
    semi x * semi (x+θ) = u ∨ semi (x+θ) * semi (x+θ+θ) = u :=
  RealProfiles.half_edges θ

/-- The arithmetic constraint on the angular lift gives the two-edge condition almost everywhere. -/
theorem Results.semi_covers {X : Type} [MeasurableSpace X] {ν : Measure X} {T : X → X} {φ : X → ℝ} {θ : ℝ} (ht : MeasurePreserving T ν ν)
    (h : ∀ᵐ x ∂ν, ∃ k : ℤ, φ (T x) = φ x+θ+k) :
    ∃ u, |u| = 1 ∧ covers ν T (semi ∘ φ) u :=
  RealProfiles.semi_covers ht h

/-- Integrated four-step inequality for any measurable sign with the preferred-edge property. -/
theorem Results.eight_steps {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {S : X → ℝ} {u : ℝ} (ht : MeasurePreserving T ν ν)
    (hf : profile F) (hs : profile S) (hu : |u| ≤ 1) (ho : covers ν T S u) :
    1-4*u*lag ν (T ∘ T) F-lag ν ((T ∘ T) ∘ T ∘ T) F ≤
      8*∫ x, 1-S x*(F x*F (T x)) ∂ν :=
  RealProfiles.eight_steps ht hf hs hu ho

/-- Lemma 2.4 with the same constant eight for all bounded real observables.
The last correlation can be used with its sign. -/
theorem Results.eight_bound {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {φ : X → ℝ} {θ : ℝ} (ht : MeasurePreserving T ν ν)
    (hf : profile F) (hm : Measurable φ)
    (h : ∀ᵐ x ∂ν, ∃ k : ℤ, φ (T x) = φ x+θ+k) :
    1-4*|lag ν (T ∘ T) F|-lag ν ((T ∘ T) ∘ T ∘ T) F ≤
      8*∫ x, |F x*F (T x)-semi (φ x)| ∂ν :=
  RealProfiles.eight_bound ht hf hm h

/-- S is the half-circle sign at double frequency. Rotation by four sectors
has two errors, zero lag-two sum and lag-four sum eight. -/
theorem Results.witness_sums  :
    (∑ i ∈ range 40, |witness i*witness (i+4) - (-1:ℤ)^(i/10)|) = 4 ∧
    (∑ i ∈ range 40, witness i*witness (i+8)) = 0 ∧
    (∑ i ∈ range 40, witness i*witness (i+16)) = 8 :=
  RealProfiles.witness_sums

/-- Sharpness of the coefficient on the discrete model. -/
theorem Results.witness_exact  :
    let d : ℝ := (↑(∑ i ∈ range 40, |witness i*witness (i+4) - (-1:ℤ)^(i/10)|))/40
    let m : ℕ → ℝ := fun k => (↑(∑ i ∈ range 40, witness i*witness (i+k)))/40
    0 < d ∧ 8*d = 1-4*|m 8|-|m 16| :=
  RealProfiles.witness_exact

/-- Dense rotations sample Haar measure on every bounded continuous real test. -/
theorem Results.orbit_mean {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {t : K} (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) :
    Tendsto (av (fun i => f (i • t))) atTop (𝓝 (∫ x, f x ∂μ)) :=
  RealProfiles.orbit_mean hd hc hf

/-- A finite atomless measure on the circle with real Fourier coefficients
has zero Cesàro mean square. No decay of individual coefficients is required. -/
theorem Results.wiener {σ : Measure Circle} [IsFiniteMeasure σ] (hs : ∀ z, σ {z} = 0) {r : ℕ → ℝ}
    (hr : ∀ i, (r i:ℂ) = ∫ z : Circle, (z:ℂ)^i ∂σ) :
    Tendsto (av (fun i => (r i)^2)) atTop (𝓝 0) :=
  RealProfiles.wiener hs hr

/-- Dense rotation and mean-square approximation suffice for the first three absolute moments on every positive stride. -/
theorem Results.powers {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {t : K} [DivisibleBy K ℤ] (hd : DenseRange fun i : ℕ => i • t)
    (hc : Continuous f) (hf : profile f) {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hz : Tendsto (av (fun i => (a i-f (i • t))^2)) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) {p : ℕ} (hp : p ≤ 3) :
    Tendsto (av (fun i => |a (k*i)|^p)) atTop (𝓝 (∫ x, |f x|^p ∂μ)) :=
  RealProfiles.powers hd hc hf ha hz hk hp

/-- The elementary limit argument, separated from the spectral theorem. -/
theorem Results.passage  {a b : ℕ → ℝ} {L e w r : ℝ}
    (hr : r ∈ Set.Icc 0 1) (he : 0 ≤ e)
    (hw : w ≤ 3/4*(1-r)*e)
    (hc : ∀ i, b i ≤ envelope (a i))
    (hd : ∀ i, 1/25000 ≤ envelope (a i)-b i+(a i)^2+(a (2*i))^2+(a (4*i))^2)
    (h₂ : ∀ k : ℕ, 0 < k → Tendsto (av (fun i => (a (k*i))^2)) atTop (𝓝 e))
    (h₃ : Tendsto (av (fun i => |a i|^3)) atTop (𝓝 w))
    (hL : Tendsto (av b) atTop (𝓝 L)) :
    L + 2*r*e ≤ 1/3 ∧ 1/25000 ≤ 1/3-L+3*e ∧ r ≤ 62500*(1/3-L) :=
  RealProfiles.passage hr he hw hc hd h₂ h₃ hL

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
    L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ) :=
  RealProfiles.horizontal ht hp hq ha hz hf h hg hi hd hw hL

/-- A small third-moment deficit controls all truncated second moments. -/
theorem Results.second_prefix {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < 1 → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 1) :
    4 * cap μ D 3 1 + 3*s^4 * cap μ D 2 1 ≤
      3*cap μ D 2 1 + 3*s*cap μ D 2 s :=
  RealProfiles.second_prefix hm hd H hs

/-- A lower Taylor estimate for the truncated second moment, including boundary atoms. -/
theorem Results.cap_step {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    cap μ D 2 s + 2*h*cap μ D 1 s + h^2*ballMass μ D s ≤ cap μ D 2 (s+h) :=
  RealProfiles.cap_step hm hd s hh

/-- The second primitive controls the error of the closed-ball mass at an interior radius. -/
theorem Results.local_control {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {D : K → ℝ} {s : ℝ} (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < 1 → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    {δ : ℝ} (he : 2*cap μ D 2 1 - 8/3 * cap μ D 3 1 ≤ δ)
    (hs : 0 < s) {h : ℝ} (hh : 0 < h) (hy : h ≤ s) (ht : s+h ≤ 1) :
    s*h^2 * |ballMass μ D s - 3*s*cap μ D 2 1| ≤ s*h^3*cap μ D 2 1 + 2*δ :=
  RealProfiles.local_control hm hd H he hs hh hy ht

/-- Interior distribution control. The left side measures the error from a
mixture of a point mass at zero and a uniform law of weight three times U2. -/
theorem Results.law_error {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0) {L : ℝ}
    (he : L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ))
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (hy : h ≤ s) (ht : s+h ≤ 1) :
    s*h^2 * |μ.real {x | 1-s ≤ |corr μ f f x|} - 3*s*U2 μ f| ≤
      s*h^3*U2 μ f+2*(1/3-L) :=
  RealProfiles.law_error hf hz he hs hh hy ht

/-- At the extremal envelope, the mixture law is exact on every interior tail. -/
theorem Results.law_exact {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} [PreconnectedSpace K] (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (he : (1:ℝ)/3 ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ))
    {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    μ.real {x | 1-s ≤ |corr μ f f x|} = 3*s*U2 μ f :=
  RealProfiles.law_exact hf hz he hs ht

/-- Unit energy of a bounded real profile forces it to be sign-valued almost everywhere. -/
theorem Results.sign_ae {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ] {f : K → ℝ} (hf : profile f) (he : energy μ f = 1) :
    ∀ᵐ y ∂μ, |f y| = 1 :=
  RealProfiles.sign_ae hf he

/-- The integrated squared distance to a projection equals the loss of energy. -/
theorem Results.square_error {K X : Type} [MeasurableSpace K] [MeasurableSpace X] {μ : Measure K} {ν : Measure X} [IsProbabilityMeasure ν] {ψ : X → K} {F : X → ℝ} {f : K → ℝ} (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) :
    Integrable (fun x => (F x-f (ψ x))^2) ν ∧
    (∫ x, (F x-f (ψ x))^2 ∂ν) = energy ν F - energy μ f :=
  RealProfiles.square_error hp ha hf h

/-- The fourth power in the second recursion equals the fourth power on the
factor. This includes a cubic penalty in Lemma 2.3. -/
theorem Results.second_recursion {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} {F : X → ℝ} {ψ : X → K} [PreconnectedSpace K] [DivisibleBy K ℤ] {t : K}
    (ht : MeasurePreserving T ν ν) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f) :
    Tendsto (av (fun i => (lag ν (T^[i]) F)^2)) atTop (𝓝 (U2 μ f)) ∧
    U2 μ f + (1-energy μ f)^3/6 ≤ envelope (∫ x, F x ∂ν) :=
  RealProfiles.second_recursion ht ha hf h hd hs

/-- Equality at the second envelope already forces the original profile
to be exactly the lift of a sign. -/
theorem Results.second_sign {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] {f : K → ℝ} {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {F : X → ℝ} {ψ : X → K} [PreconnectedSpace K] (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) (he : U2 μ f = envelope (∫ x, F x ∂ν)) :
    (∀ᵐ y ∂μ, |f y| = 1) ∧ (∀ᵐ x ∂ν, F x = f (ψ x)) :=
  RealProfiles.second_sign hp ha hf h he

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
    L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ) :=
  RealProfiles.recursive_bound ht hp hq ha hz hf h hg hi hd hs hs' hL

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
        s*u^3*U2 μ f+2*(1/3-L) :=
  RealProfiles.concentration ht hp hq ha hz hf h hg hi hd hs hs' hL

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
      μ.real {x | 1-s ≤ |corr μ f f x|} = 3*s*U2 μ f :=
  RealProfiles.extremal ht hp hq ha hz hf h hg hi hd hs hs' hL

/-- The sharp normalized coefficient follows from the balanced, almost
balanced and one pure shift. This is a statement for every linear test. -/
theorem Results.design {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    (hf : ∀ k : ℕ, 0 < k → 2*k ≤ r → 0 ≤ L (shiftType k k))
    (hg : ∀ k : ℕ, 0 < k → 2*k+1 ≤ r → 0 ≤ L (shiftType (k+1) k))
    (hu : 0 ≤ L (shiftType m 0)) :
    removed r m * L (fun _ => 1) ≤ L (fun y => baseShift y^r) :=
  RealProfiles.design hm hr ht hf hg hu

/-- The coefficient in design cannot be increased even if every type of
nontrivial shift is permitted. -/
theorem Results.design_optimal {r m : ℕ} (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1) (a : ℝ) :
    a ≤ removed r m ↔ ∀ P : (ℝ → ℝ) →ₗ[ℝ] ℝ, P (fun _ => 1) = 1 →
      (∀ i j : ℕ, 0 < i+j → i+j ≤ r → 0 ≤ P (shiftType i j)) →
      a ≤ P (fun y => baseShift y^r) :=
  RealProfiles.design_optimal hm hr ht a

/-- The functional giving the converse has nonnegative Bernstein weights,
so the converse is valid for tests with arbitrary nonnegative level masses. -/
theorem Results.dual_weights {r m : ℕ} (hr : r ≤ m+1) (s : ℕ) (hs : s ≤ r) :
    0 ≤ endpoint m (fun y => (5*(1-y)/8)^s * (baseShift y)^(r-s)) :=
  RealProfiles.dual_weights hr s hs

/-- The removed coefficient lies strictly between zero and one for every positive odd index in range. -/
theorem Results.removed_range {r m : ℕ} (hm : Odd m) (hr : m ≤ r) :
    0 < removed r m ∧ removed r m < 1 :=
  RealProfiles.removed_range hm hr

/-- Dimension-sensitive improvement of Theorem 9.3, conditional on the
averaged finite tests. Here u is the mean and v is the second moment.
The two functional values state the total mass and the constant coefficient. -/
theorem Results.margin {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ} (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    {d u v : ℝ} (hv : u^2 ≤ v) (hd : 0 ≤ d)
    (hs : ∀ i j : ℕ, 0 < i+j → i+j ≤ r → 0 ≤ L (shiftType i j))
    (h₀ : L (fun _ => 1) = d-7/300+2/15*v)
    (h₁ : L (fun y => baseShift y^r) = d-7/300+2/15*u^2) :
    max 0 (7/300 - 2/15*u^2 + 2/15*(v-u^2)*removed r m/(1-removed r m)) ≤ d ∧
    max 0 ((9-64*u^2)/500) ≤ d :=
  RealProfiles.margin hm hr ht hv hd hs h₀ h₁

end
end RealProfiles
end
