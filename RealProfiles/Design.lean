module

public import RealProfiles.Balanced

/-! # The optimal coefficient for mixtures of fifth-torsion translations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

variable {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
/-- The sharp normalized coefficient follows from the balanced, almost
balanced and one pure shift. This is a statement for every linear test. -/
theorem design (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1)
    (hf : ∀ k : ℕ, 0 < k → 2*k ≤ r → 0 ≤ L (shiftType k k))
    (hg : ∀ k : ℕ, 0 < k → 2*k+1 ≤ r → 0 ≤ L (shiftType (k+1) k))
    (hu : 0 ≤ L (shiftType m 0)) :
    removed r m * L (fun _ => 1) ≤ L (fun y => baseShift y^r) := by
  let P := L - L (fun _ => 1) • endpointMap m
  have hp (f : ℝ → ℝ) : P f = L f-L (fun _ => 1)*endpointMap m f := rfl
  have hc : P (fun _ => 1) = 0 := by rw [hp,endpoint_one,mul_one,sub_self]
  have hw (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : P (shiftType i j) = L (shiftType i j) := by
    rw [hp]
    have hq : endpointMap m (shiftType i j) = 0 := by
      change endpoint m (shiftType i j) = 0
      simp [endpoint,shiftType,zero_pow hi.ne',zero_pow hj.ne']
    rw [hq,mul_zero,sub_zero]
  have ha (k : ℕ) (hk : 0 < k) (h : 2*k ≤ r) : 0 ≤ P (shiftType k k) := by
    rw [hw _ _ hk hk]; exact hf k hk h
  have hb (k : ℕ) (hk : 0 < k) (h : 2*k+1 ≤ r) : 0 ≤ P (shiftType (k+1) k) := by
    rw [hw _ _ (by omega) hk]; exact hg k hk h
  have hh : endpointMap m (shiftType m 0) = 0 := endpoint_odd hm
  have ht' : 0 ≤ P (shiftType m 0) := by rw [hp,hh,mul_zero,sub_zero];exact hu
  have hl := positive_tests hm hr ht hc ha hb ht'
  rw [hp,endpoint_base] at hl
  linarith

/-- The coefficient in design cannot be increased even if every type of
nontrivial shift is permitted. -/
theorem design_optimal (hm : Odd m) (hr : m ≤ r) (ht : r ≤ m+1) (a : ℝ) :
    a ≤ removed r m ↔ ∀ P : (ℝ → ℝ) →ₗ[ℝ] ℝ, P (fun _ => 1) = 1 →
      (∀ i j : ℕ, 0 < i+j → i+j ≤ r → 0 ≤ P (shiftType i j)) →
      a ≤ P (fun y => baseShift y^r) := by
  constructor
  · intro ha P hp h
    have hv := design (L:=P) hm hr ht
      (fun k hk hx => h k k (by omega) (by omega))
      (fun k hk hx => h (k+1) k (by omega) (by omega))
      (h m 0 (by simpa using hm.pos) (by simpa using hr))
    rw [hp,mul_one] at hv
    exact ha.trans hv
  · intro h
    rw [← endpoint_base]
    exact h (endpointMap m) (endpoint_one m) fun _ _ h₁ h₂ => endpoint_pos ht hm h₁ h₂

end
end RealProfiles
end
