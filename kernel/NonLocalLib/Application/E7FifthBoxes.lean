module

public import NonLocalLib.Application.E7FifthSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod

/-!
# E7 · Testing the bound on bounded spacetime rectangles

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
The test estimates are local. The coercive floor requires no
second moment of the unknown solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

def box (U : ℝ → E → ℝ) (l t : ℝ) (S : Set E) : ℝ :=
  ∫ τ in Icc l t, ∫ x in S, U τ x

omit [Nontrivial E] in
theorem box_integrable (hW : Smooth s c k δ μ L W) (hl : 0 ≤ l)
    (hS : S ⊆ closedBall (0:E) R) (t : ℝ) :
    IntegrableOn (fun τ => ∫ x in S, W τ x) (Icc l t) := by
  let := FiniteDimensional.proper ℝ E
  have hi : Integrable (fun p : ℝ × E => W p.1 p.2)
      ((volume.restrict (Icc l t)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × E => W p.1 p.2)
        (Icc l t ×ˢ closedBall (0:E) R) :=
      hW.cont.mono (fun _ hp => ⟨hl.trans hp.1.1,mem_univ _⟩)
    exact (hc.integrableOn_compact (isCompact_Icc.prod
      (isCompact_closedBall _ _))).mono_set (fun _ hp => ⟨hp.1,hS hp.2⟩)
  exact hi.integral_prod_left

theorem box_upper (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hB : 0 < B) (hB' : B ≤ 2*A) (hη : 0 < η) (hμ : μ ≤ η)
    (hC : Speed E s c k a A L C) (hW : Smooth s c k δ μ L W)
    (h₀ : ∀ z, W 0 z ≤ B * exp (-a*‖z‖)) (hl : 0 ≤ l) (ht : l < t)
    (hm : MeasurableSet S) (hS : S ⊆ closedBall (0:E) R) :
    box W l t S ≤ (t-l)*(exp (C*t)*
      (B * (∫ x in S, exp (-a*‖x‖)) + volume.real S * (η*(1+R^2)))) := by
  let := FiniteDimensional.proper ℝ E
  have hvol : volume S < ⊤ := (measure_mono hS).trans_lt measure_closedBall_lt_top
  let F := fun z : E => B * exp (-a*‖z‖) + η*(1+R^2)
  have h₁ : IntegrableOn (fun z : E => B * exp (-a*‖z‖)) S :=
    ((exponential_int E ha).const_mul B).integrableOn
  have h₂ : IntegrableOn (fun _ : E => η*(1+R^2)) S := integrableOn_const hvol.ne
  have hx : IntegrableOn (fun z => exp (C*t) * F z) S :=
    (h₁.add h₂).const_mul _
  have heb (τ : ℝ) (hτ : τ ∈ Icc l t) :
      (∫ x in S, W τ x) ≤ ∫ x in S, exp (C*t)*F x := by
    have hτ₀ := hl.trans hτ.1
    refine setIntegral_mono_on (hW.space τ hτ₀).integrableOn hx hm ?_
    intro z hz
    have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hS hz
    apply (comparison hs hc hk ha hB hB' hη hμ hC hW h₀ hτ₀ z).trans
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hC.pos.le))
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) 1) hη.le) _)
      (by positivity) (exp_pos _).le
  have he := setIntegral_mono_on (box_integrable hW hl hS t)
    (integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne) measurableSet_Icc heb
  unfold box
  apply he.trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ht.le),smul_eq_mul,
    integral_const_mul]
  unfold F
  rw [integral_add h₁ h₂,integral_const_mul,setIntegral_const,smul_eq_mul]

#print axioms box_upper

end NonLocalLib.Application.E7Fifth
