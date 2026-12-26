module

public import NonLocalLib.Application.F4InteriorTailTest
public import NonLocalLib.Application.F4ContinueDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, dyadic limits of incremental quotients

A mixed second difference bound at every pair of steps produces
an additive map in the limit and a quantitative first-order remainder.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

def inc (u : X → ℝ) (h : X) (x : X) := u (x+h)-u x

def Mixed (u : X → ℝ) (Ω : Set X) (α A : ℝ) :=
  ∀ x ∈ Ω, ∀ h k : X,
    |inc u k (x+h) - inc u k x| ≤ A * (max ‖h‖ ‖k‖)^(1+α)

def mesh (j : ℕ) : ℝ := (1/2:ℝ)^j
def slopeRatio (α : ℝ) := (1/2:ℝ)^α
def approxAt (u : X → ℝ) (x h : X) (j : ℕ) :=
  (mesh j)⁻¹ * inc u (mesh j • h) x

theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity
theorem mesh_step (j : ℕ) : mesh (j+1) = mesh j / 2 := by
  unfold mesh
  rw [pow_succ]
  ring

theorem ratio_positive (α : ℝ) : 0 < slopeRatio α :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem ratio_small (hα : 0 < α) : slopeRatio α < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hα

theorem mesh_power (α : ℝ) (j : ℕ) : (mesh j)^α = slopeRatio α ^ j := by
  rw [mesh,slopeRatio,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]

theorem mixed_scaled (hM : Mixed u Ω α A) (hx : x ∈ Ω) (h k : X) (j : ℕ) :
    (mesh j)⁻¹ * |inc u (mesh j • k) (x+mesh j • h) - inc u (mesh j • k) x| ≤
      (A * (max ‖h‖ ‖k‖)^(1+α)) * slopeRatio α ^ j := by
  have hp := mesh_pos j
  refine (mul_le_mul_of_nonneg_left (hM x hx _ _) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le,
    ← mul_max_of_nonneg _ _ hp.le,
    Real.mul_rpow hp.le (le_max_of_le_left (norm_nonneg _)),
    Real.rpow_add hp,Real.rpow_one,mesh_power]
  field_simp

theorem slope_step (hM : Mixed u Ω α A) (hx : x ∈ Ω) (hA : 0 ≤ A) (hα : 0 < α)
    (h : X) (j : ℕ) :
    dist (approxAt u x h j) (approxAt u x h (j+1)) ≤
      (A*‖h‖^(1+α))*slopeRatio α^j := by
  have hp := mesh_pos j
  let w := mesh (j+1) • h
  have hw : w+w = mesh j • h := by
    unfold w
    rw [← add_smul,mesh_step,add_halves]
  have he : approxAt u x h j - approxAt u x h (j+1) =
      (mesh j)⁻¹ * (inc u w (x+w) - inc u w x) := by
    rw [approxAt,approxAt,← hw]
    change (mesh j)⁻¹ * inc u (w+w) x - (mesh (j+1))⁻¹ * inc u w x = _
    rw [mesh_step]
    unfold inc
    rw [add_assoc]
    field_simp
    ring
  have hle := mixed_scaled hM hx h h (j+1)
  rw [max_self,pow_succ] at hle
  rw [Real.dist_eq,he,abs_mul,abs_of_pos (by positivity)]
  have hmesh : (mesh j)⁻¹ ≤ (mesh (j+1))⁻¹ :=
    (inv_le_inv₀ hp (mesh_pos _)).mpr (by rw [mesh_step]; linarith)
  exact (mul_le_mul_of_nonneg_right hmesh (abs_nonneg _)).trans
    (hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg (ratio_positive α).le _) (ratio_small hα).le)
      (by positivity)))

theorem slopes_exist (hM : Mixed u Ω α A) (hx : x ∈ Ω) (hA : 0 ≤ A) (hα : 0 < α) :
    ∃ f : X → ℝ, ∀ h, Tendsto (approxAt u x h) atTop (𝓝 (f h)) := by
  have hlim (h : X) := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (ratio_small hα) (slope_step hM hx hA hα h))
  exact ⟨fun h => (hlim h).choose,fun h => (hlim h).choose_spec⟩

theorem slopes_additive (hM : Mixed u Ω α A) (hx : x ∈ Ω) (hα : 0 < α)
    (hf : ∀ h, Tendsto (approxAt u x h) atTop (𝓝 (f h))) (h k : X) :
    f (h+k) = f h + f k := by
  have hlim := (hf (h+k)).sub ((hf h).add (hf k))
  have hh : Tendsto (fun j => A*(max ‖h‖ ‖k‖)^(1+α)*slopeRatio α^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_positive α).le
      (ratio_small hα)).const_mul (A*(max ‖h‖ ‖k‖)^(1+α))
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hlim (squeeze_zero_norm (fun j => ?_) hh)
  have he : approxAt u x (h+k) j - (approxAt u x h j + approxAt u x k j) =
      (mesh j)⁻¹ * (inc u (mesh j • k) (x+mesh j • h) - inc u (mesh j • k) x) := by
    simp only [approxAt,inc,smul_add,add_assoc]
    ring
  change ‖approxAt u x (h+k) j - (approxAt u x h j + approxAt u x k j)‖ ≤ _
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (mesh_pos j))]
  exact mixed_scaled hM hx h k j

theorem slope_remainder (hM : Mixed u Ω α A) (hx : x ∈ Ω) (hA : 0 ≤ A) (hα : 0 < α)
    (hf : ∀ h, Tendsto (approxAt u x h) atTop (𝓝 (f h))) (h : X) :
    |inc u h x - f h| ≤ A/(1-slopeRatio α) * ‖h‖^(1+α) := by
  have hh := dist_le_of_le_geometric_of_tendsto₀ _ _ (ratio_small hα)
    (slope_step hM hx hA hα h) (hf h)
  simpa [Real.dist_eq,approxAt,mesh,div_mul_eq_mul_div] using hh

#print axioms slopes_exist
#print axioms slopes_additive

end NonLocalLib.Application.F4.Weak
