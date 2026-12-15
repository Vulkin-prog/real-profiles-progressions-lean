module

public import RealProfiles.Torsion
public import RealProfiles.DualWalk

/-! # Two functional recurrences for the fifth-torsion design -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

variable {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
/-- Entries for the constant target in the normalized variable. -/
def baseRow (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (n k : ℕ) :=
  L (fun y => (baseShift y)^n * (prodShift y)^k)

/-- Signed difference between the two pure directions. -/
def pureRow (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (m n k : ℕ) :=
  L (fun y => (2^m*(-y)^n-(1+y)^n)*(prodShift y)^k)

/-- The row of odd balanced shifts. -/
def midRow (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) :=
  L (fun y => midShift y*(prodShift y)^k)

theorem base_first (k : ℕ) : baseRow L 1 k = baseRow L 0 k/6+5*midRow L k/6 := by
  unfold baseRow midRow
  rw [show (fun y => (baseShift y)^1 * (prodShift y)^k) =
    (1/6:ℝ) • (fun y => (baseShift y)^0 * (prodShift y)^k) +
    (5/6:ℝ) • (fun y => midShift y*(prodShift y)^k) by
      funext y; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,baseShift,midShift];ring,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem base_rec (n k : ℕ) : baseRow L (n+2) k = baseRow L (n+1) k/8 +
    3*baseRow L n k/32 + 25*baseRow L n (k+1)/32 := by
  unfold baseRow
  rw [show (fun y => (baseShift y)^(n+2) * (prodShift y)^k) =
    (1/8:ℝ) • (fun y => (baseShift y)^(n+1) * (prodShift y)^k) +
    (3/32:ℝ) • (fun y => (baseShift y)^n * (prodShift y)^k) +
    (25/32:ℝ) • (fun y => (baseShift y)^n * (prodShift y)^(k+1)) by
      funext y; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,baseShift,prodShift];ring,
      map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem pure_rec (n k : ℕ) : pureRow L m (n+2) k =
    pureRow L m (n+1) k+2*pureRow L m n (k+1) := by
  unfold pureRow
  rw [show (fun y => (2^m*(-y)^(n+2)-(1+y)^(n+2))*(prodShift y)^k) =
    (fun y => (2^m*(-y)^(n+1)-(1+y)^(n+1))*(prodShift y)^k) +
    (2:ℝ) • (fun y => (2^m*(-y)^n-(1+y)^n)*(prodShift y)^(k+1)) by
      funext y; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,prodShift];ring,
      map_add,map_smul,smul_eq_mul]

theorem pure_zero (k : ℕ) : pureRow L m 0 k = (2^m-1)*baseRow L 0 k := by
  unfold pureRow baseRow
  simp only [pow_zero,one_mul,mul_one]
  exact L.map_smul (2^m-1) (fun y => prodShift y^k)

theorem pure_first (k : ℕ) : pureRow L m 1 k =
    (2^m-2)/3*baseRow L 0 k - 4*(2^m+1)/3*midRow L k := by
  unfold pureRow baseRow midRow
  rw [show (fun y => (2^m*(-y)^1-(1+y)^1)*(prodShift y)^k) =
    ((2^m-2)/3:ℝ) • (fun y => (baseShift y)^0 * (prodShift y)^k) -
    (4*(2^m+1)/3:ℝ) • (fun y => midShift y*(prodShift y)^k) by
      funext y; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,midShift];ring,
      map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end
end RealProfiles
end
