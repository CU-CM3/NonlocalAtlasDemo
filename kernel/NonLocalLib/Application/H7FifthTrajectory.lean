module

public import NonLocalLib.Application.H7FifthCombine
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Identification with the continuous inverse-transform trajectory
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}
variable {T : E →ₗ[ℂ] E} {f : E}
  {F G P Q : ℂ → E} {C D M : ℝ}

/-- Sectorial initial-value formula. For smooth data f is the strong load
and the initial vector is T f; for rough data the initial vector is f. -/
def trajectory (smooth : Bool) (α t θ : ℝ) (T : E →ₗ[ℂ] E) (f : E) : E :=
  timeTerm smooth T f - fullContour t t⁻¹ θ (exactTime smooth α T (resolve T f))

theorem zero_finite (t δ R θ : ℝ) :
    finiteContour t δ R θ (0 : ℂ → E) = 0 := by
  simp [finiteContour,contour,branch]

variable [CompleteSpace E]

theorem contour_split (A : Narrow K d θ) (a : Sector τ t⁻¹ R θ)
    (ha : 0 < α) (ha' : α < 1) (S : Sectorial T K) (Q : Sectorial U K)
    (smooth : Bool) (f g : E) :
    contourError smooth α τ t R θ T U f g =
      (0 - fullContour t t⁻¹ θ (spatial smooth α T U f (resolve T f) (resolve U f))) +
      (finiteContour t t⁻¹ R θ (discreteTime smooth τ (spectrum α τ) U (resolve U g)) -
        fullContour t t⁻¹ θ (exactTime smooth α U (resolve U g))) ∧
    contourIntegrable (spatial smooth α T U f (resolve T f) (resolve U f)) t θ := by
  obtain ⟨D,hD,clk⟩ := clock_bound
  have hK := zero_lt_one.trans_le A.size
  have ht := inv_pos.mp a.radius
  let N := continuousOperator S hK - continuousOperator Q hK
  have e : ∀ x, ‖T x-U x‖ ≤ ‖N‖*‖x‖ := fun x => N.le_opNorm x
  have l := resolves S hK f
  have m := resolves Q hK f
  have j := resolves Q hK g
  have p := canonical_spectral A a ha ha'
  have hs := space_comparison A a ha.le ha'.le S Q l m (norm_nonneg N) e
    (whole_space A ht ha.le ha'.le S Q l m smooth)
  have hy := time_comparison A a ha.le ha'.le hD clk p Q j
    (finite_time A a p Q j smooth) (whole_time A ht ha.le ha'.le Q j smooth)
  have hh := hs.pair_difference a
  rw [zero_finite] at hh
  refine ⟨?_,full_integrability hs a⟩
  rw [hh,hy.pair_difference a,contourError,smul_add,H9Continue.normalization,one_div]

theorem trajectory_error (A : Narrow K d θ) (a : Sector τ t⁻¹ R θ)
    (ha : 0 < α) (ha' : α < 1) (S : Sectorial T K) (Q : Sectorial U K)
    (hg : U f = U g) {v : E}
    (h : timeTerm smooth U g - v =
      finiteContour t t⁻¹ R θ (discreteTime smooth τ (spectrum α τ) U (resolve U g))) :
    contourError smooth α τ t R θ T U f g = trajectory smooth α t θ T f - v := by
  obtain ⟨he,hi⟩ := contour_split A a ha ha' S Q smooth f g
  have ht := inv_pos.mp a.radius
  have hv := full_congr A ht (F := fun z =>
    spatial smooth α T U f (resolve T f) (resolve U f) z +
      exactTime smooth α U (resolve U g) z)
    (G := fun z => exactTime smooth α T (resolve T f) z +
      constantSymbol (timeTerm smooth U g - timeTerm smooth T f) z)
    (fun _ hz => combined_symbol A ha ha' S Q hg smooth hz)
  rw [full_add hi (time_integrable A a ha ha' Q g smooth),
    full_add (time_integrable A a ha ha' S f smooth) (constant_integrable A ht _),
    full_unit A ht] at hv
  rw [he,← h,trajectory,eq_sub_of_add_eq hv]
  abel

#print axioms trajectory_error

end NonLocalLib.Application.H7.Fifth
