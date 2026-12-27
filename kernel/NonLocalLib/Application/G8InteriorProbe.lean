module

public import NonLocalLib.Application.G8InteriorWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaled compact tests for the weak equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}

def coord (x : E) (r : ℝ) (y : E) := r⁻¹ • (y-x)
def probe (x : E) (r : ℝ) (v y : E) := field (coord x r y) v

theorem coord_norm (hr : 0 < r) (x y : E) :
    ‖coord x r y‖ = r⁻¹ * dist y x := by
  rw [coord,norm_smul,Real.norm_of_nonneg (by positivity),dist_eq_norm]

theorem coord_out (hr : 0 < r) (hy : y ∉ ball x r) : 1 ≤ ‖coord x r y‖ := by
  rw [coord_norm hr,le_inv_mul_iff₀ hr,mul_one]
  exact not_lt.mp hy

theorem coord_half (x : E) (r : ℝ) (y : E) :
    coord x (r/2) y = (2:ℝ) • coord x r y := by
  rw [coord,coord,smul_smul,inv_div,div_eq_mul_inv]

theorem coord_smooth (x : E) (r : ℝ) : ContDiff ℝ ∞ (coord x r) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

theorem coord_deriv (x : E) (r : ℝ) (y : E) :
    HasFDerivAt (coord x r) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
  ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹

theorem probe_deriv (x : E) (r : ℝ) (v y w : E) :
    directional (probe x r v) w y = r⁻¹ * fderiv ℝ field (coord x r y) w v := by
  have h := ((field_smooth.differentiable (by simp) _).hasFDerivAt.comp y
    (coord_deriv x r y)).clm_apply (hasFDerivAt_const v y)
  unfold directional
  change fderiv ℝ (fun z => (field ∘ coord x r) z v) y w = _
  rw [h.fderiv]
  simp [smul_eq_mul]

theorem probe_symm (x : E) (r : ℝ) (v y w : E) :
    directional (probe x r v) w y = directional (probe x r w) v y := by
  rw [probe_deriv,probe_deriv,field_symmetric]

theorem probe_div (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (x y : E) (r : ℝ) :
    ∑ i, directional (probe x r (b i)) (b i) y =
      r⁻¹ * (weight (coord x r y) - 2^(finrank ℝ E)*weight (coord x (r/2) y)) := by
  simp_rw [probe_deriv,← Finset.mul_sum,telescope,coord_half]

variable [FiniteDimensional ℝ E]

theorem rescaled_test (hr : 0 < r) (hi : closedBall x r ⊆ Ω)
    (hs : ContDiff ℝ ∞ ψ) (hv : ∀ z, 1 ≤ ‖z‖ → ψ z = 0) :
    Test Ω (fun y => ψ (coord x r y)) := by
  have h : tsupport (fun y => ψ (coord x r y)) ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    exact ball_subset_closedBall (by_contra fun hn => hy (hv _ (coord_out hr hn)))
  exact ⟨hs.comp (coord_smooth _ _),(isCompact_closedBall x r).of_isClosed_subset
    (isClosed_tsupport _) h,h.trans hi⟩

theorem probe_test (hr : 0 < r) (hi : closedBall x r ⊆ Ω) (v : E) :
    Test Ω (probe x r v) :=
  rescaled_test (ψ:=fun z => field z v) hr hi (field_smooth.clm_apply contDiff_const)
    (fun z hz => by rw [(vanish_large hz).2]; rfl)

theorem weight_test (hr : 0 < r) (hi : closedBall x r ⊆ Ω) :
    Test Ω (fun y => weight (coord x r y)) :=
  rescaled_test hr hi weight_smooth (fun _ h => (vanish_large h).1)

end NonLocalLib.Application.G8.Interior
