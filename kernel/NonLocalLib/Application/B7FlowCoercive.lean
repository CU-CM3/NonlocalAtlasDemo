module

public import NonLocalLib.Application.B7FlowGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Construct a weak evolution in the coercive case

The pivot is J. By Riesz identification the dual derivative d takes values in V.
The integral equation keeps the initial load, including nonsmooth L² data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}


def Primitive (J : V →L[ℝ] H) (x : H) (u d : Paths T V) :=
  ∀ᵐ t ∂clock T, gram J (u t) = adjoint J x + past d t

theorem primitive_of_test (J : V →L[ℝ] H) (A : Paths T V →L[ℝ] Paths T V)
    (x : H) (f u : Paths T V) (hu : ∀ w, ⟪u,row J A w⟫ = load J x f w) :
    Primitive J x u (f-A u) := by
  have he : lift T (gram J) u = fixed T (adjoint J x) + left (f-A u) := by
    apply ext_inner_right ℝ
    intro w
    have h := hu w
    rw [row_pair] at h
    change _ + _ = ⟪x,J (total w)⟫ + ⟪f,right w⟫ at h
    rw [inner_add_left,fixed_pair,adjoint_inner_left,triangle,inner_sub_left]
    linarith only [h]
  filter_upwards [lift_ae (gram J) u, fixed_ae (T := T) (adjoint J x),
    Lp.coeFn_add (fixed T (adjoint J x)) (left (f-A u)),left_ae (f-A u)] with t hg hx ha hl
  rw [← hg,he,ha,Pi.add_apply,hx,hl]

theorem scalar_apriori {a b R : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hr : 0 ≤ R)
    (h : b^2/2 + m*a^2 ≤ a*R) :
    a ≤ m⁻¹*R ∧ b ≤ (1 + m⁻¹)*R := by
  have h₁ : a ≤ m⁻¹*R := by
    rw [le_inv_mul_iff₀ hm]
    rcases ha.eq_or_lt with h₀|hp
    · rw [← h₀,mul_zero]; exact hr
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [h,sq_nonneg b]
  refine ⟨h₁,?_⟩
  have h₂ : b ≤ a+R := by
    nlinarith only [h,sq_nonneg (a-R),mul_nonneg hm.le (sq_nonneg a),ha,hr]
  linarith only [h₁,h₂]

theorem load_bound (J : V →L[ℝ] H) (hm : 0 < m)
    (hc : ∀ z, m * ‖z‖^2 ≤ ⟪A z,z⟫) (x : H) (f w : Paths T V) :
    |load J x f w| ≤ ((1+m⁻¹)*(‖f‖+‖x‖)) * ‖row J A w‖ := by
  have h := real_inner_le_norm (right w) (row J A w)
  rw [row_diag] at h
  obtain ⟨ha,hb⟩ := scalar_apriori hm (norm_nonneg _) (norm_nonneg _)
    ((add_le_add le_rfl (hc (right w))).trans h)
  change |⟪x,J (total w)⟫ + ⟪f,right w⟫| ≤ _
  refine (abs_add_le _ _).trans ?_
  have h₁ := (abs_real_inner_le_norm x (J (total w))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg x))
  have h₂ := (abs_real_inner_le_norm f (right w)).trans
    (mul_le_mul_of_nonneg_left ha (norm_nonneg f))
  linarith only [h₁,h₂,mul_nonneg (norm_nonneg f) (norm_nonneg (row J A w))]

theorem coercive_exists (J : V →L[ℝ] H) (hm : 0 < m)
    (hc : ∀ z, m * ‖z‖^2 ≤ ⟪A z,z⟫) (x : H) (f : Paths T V) :
    ∃ u : Paths T V, ‖u‖ ≤ (1+m⁻¹)*(‖f‖+‖x‖) ∧ Primitive J x u (f-A u) := by
  obtain ⟨u,hu,he⟩ := represent _ _ (by positivity) (load_bound J hm hc x f)
  exact ⟨u,hu,primitive_of_test J A x f u he⟩

#print axioms coercive_exists

end NonLocalLib.Application.B7.Flow
