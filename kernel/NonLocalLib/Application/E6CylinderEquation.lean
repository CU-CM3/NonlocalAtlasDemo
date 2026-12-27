module

public import NonLocalLib.Application.E6CylinderData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The elliptic equation with arbitrary finite energy tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E6Mild (Resolver)
open E6StepMoment NonLocalLib.Kernel ContractiveExtension ImplicitFlow
open E6Continue.Clock (mu mu_pos)
open E6EulerConvergence (Approx)
open E6EulerDefect (loss)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {m h c B : ℝ} {f g : bounded ν} {J : Resolver ν}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {Z : ℝ → bounded ν → H} {hm : 0 < m}

/-- One Euler step. Time scaling is separated from the fixed positive
normalization. The L² equations use bounded data on a finite domain. -/
structure Scheme (T : H →L[ℝ] Base ν) (hm : 0 < m) (c : ℝ)
    (J : Resolver ν) (Z : ℝ → bounded ν → H) : Prop extends Compare J where
  positive : 0 < c
  dense : DenseRange T
  trace : ∀ h > 0, ∀ f, T (Z h f) = state hm (J h f)
  eqn : ∀ h > 0, ∀ f, ∀ P, ⟪data (J h f) - data f,T P⟫ = -(h*c)*⟪Z h f,P⟫

theorem neg_pair (a : ℝ) (U V : H) : -⟪a • U,V⟫ = -a * ⟪U,V⟫ := by
  rw [real_inner_smul_left,neg_mul]

section Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} [IsFiniteMeasure (μ.restrict Ω)]
  {hb : Bornology.IsBounded Ω} {σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
  {K : Resolver (μ.restrict Ω)} {W : ℝ → bounded (μ.restrict Ω) → chamber μ Ω hσ}

theorem Resolves.scheme (hK : Resolves μ hb hσ m K W) (ho : IsOpen Ω) (hm : 0 < m) :
    Scheme (tr μ hb hσ) hm (mu σ) K W := by
  refine ⟨hK.compare ho hm,mu_pos hσ,dense_trace ho hb μ hσ,?_,?_⟩
  · intro h hh f
    obtain ⟨_,he⟩ := hK h hh f
    apply Lp.ext
    filter_upwards [he,state_ae hm (K h f)] with x hx hx'
    rw [hx',hx,response,invert hm]
  intro h hh f P
  obtain ⟨hu,he⟩ := hK h hh f
  refine (dense μ Ω hσ).induction_on P
    (isClosed_eq (continuous_const.inner (tr μ hb hσ).continuous)
      (continuous_const.mul (continuous_const.inner continuous_id))) ?_
  intro a
  have hh' := hu.balance.eqn a
  refine Eq.trans ?_ (hh'.trans (neg_pair _ (W h f) (embed μ Ω hσ a)))
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (data (K h f)) (data f),
    data_ae (K h f),data_ae f,he,tr_test_ae (μ := μ) ho hb hσ a] with x hx hv hf hr ht
  rw [Real.inner_apply,hx,Pi.sub_apply,hv,hf,hr,ht,Pi.sub_apply]

end Realization

theorem Scheme.loss_pair (S : Scheme T hm c J Z) (hh : 0 < h)
    (f : bounded ν) :
    Integrable (loss m (J h f).val f.val) ν ∧
    (∫ x, loss m (J h f).val f.val x ∂ν) =
      ⟪data (J h f) - data f,T (Z h f) - state hm f⟫ := by
  let u := J h f
  have he : loss m u.val f.val =ᵐ[ν] fun x =>
      ⟪(data u - data f) x,(state hm u - state hm f) x⟫ := by
    filter_upwards [Lp.coeFn_sub (data u) (data f),Lp.coeFn_sub (state hm u) (state hm f),
      data_ae u,data_ae f,state_ae hm u,state_ae hm f] with x hx hy hu hf hu' hf'
    rw [Real.inner_apply,hx,hy,Pi.sub_apply,Pi.sub_apply,hu,hf,hu',hf',loss]
  rw [S.trace h hh,L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he.symm,integral_congr_ae he⟩

theorem Scheme.loss_bound (S : Scheme T hm c J Z) (hh : 0 < h)
    (f : bounded ν) (P : H) :
    (∫ x, loss m (J h f).val f.val x ∂ν) ≤ h*c*‖P‖^2 +
      ‖data (J h f)-data f‖ * ‖T P-state hm f‖ := by
  rw [(S.loss_pair hh f).2,show T (Z h f) - state hm f =
    T (Z h f)-T P+(T P-state hm f) by abel,inner_add_right,inner_sub_right,
      S.eqn h hh f _,S.eqn h hh f _,real_inner_self_eq_norm_sq]
  apply add_le_add _ (real_inner_le_norm _ _)
  have he : ⟪Z h f,P⟫ ≤ ‖Z h f‖^2 + ‖P‖^2 := by
    have hx := sq_nonneg ‖Z h f-P‖
    rw [norm_sub_sq_real] at hx
    linarith only [hx,sq_nonneg ‖Z h f‖,sq_nonneg ‖P‖]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hh S.positive).le]

end NonLocalLib.Application.E6Cylinder
