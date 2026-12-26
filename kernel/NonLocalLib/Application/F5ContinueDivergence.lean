module

public import NonLocalLib.Application.F5RoundTwoViscosity
public import NonLocalLib.Application.F5RoundTwo
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, classical perimeter as the supremum of divergence tests

A bounded perimeter is specified by all compactly supported C¹ vector
fields of norm at most one. The minimum property compares this bound
to every bound for a competitor equal outside a compact subset.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {E F Ω : Set (Space n)} {e x : Space n}
  {V W : Space n → Space n} {f : Space n → ℝ} {P : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

def div (b : OrthonormalBasis (Fin n) ℝ X) (V : X → X) (x : X) :=
  ∑ i, ⟪b i,fderiv ℝ V x (b i)⟫

structure Field (Ω : Set X) (V : X → X) : Prop where
  smooth : ContDiff ℝ 1 V
  compact : HasCompactSupport V
  inside : tsupport V ⊆ Ω
  bound : ∀ x, ‖V x‖ ≤ 1

def Bounds (b : OrthonormalBasis (Fin n) ℝ X) (Ω E : Set X) (P : ℝ) :=
  ∀ V, Field Ω V → (∫ x in E, div b V x) ≤ P

def Minimal (b : OrthonormalBasis (Fin n) ℝ X) (Ω E : Set X) :=
  ∃ P : ℝ, Bounds b Ω E P ∧ ∀ F : Set X, MeasurableSet F →
    (∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, x ∈ F ↔ x ∈ E) →
      ∀ Q : ℝ, Bounds b Ω F Q → P ≤ Q

theorem int_deriv (hd : ContDiff ℝ 1 V) (hc : HasCompactSupport V) (e : X) :
    Integrable (fun x => fderiv ℝ V x e) vol := by
  exact ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g:=fun L : X →L[ℝ] X => L e) rfl)

theorem int_div (b : OrthonormalBasis (Fin n) ℝ X)
    (hd : ContDiff ℝ 1 V) (hc : HasCompactSupport V) : Integrable (div b V) vol :=
  integrable_finsetSum _ fun i _ => (innerSL ℝ (b i)).integrable_comp (int_deriv hd hc _)

theorem div_zero (b : OrthonormalBasis (Fin n) ℝ X)
    (hd : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    (∫ x, div b V x) = 0 := by
  have hh (e : X) : (∫ x, fderiv ℝ V x e) = 0 := by
    have hi := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ:=vol)
      (f:=fun _ => (1:ℝ)) (g:=V) (v:=e) (by simp) (by simpa using int_deriv hd hc e)
      (by simpa using hd.continuous.integrable_of_hasCompactSupport hc (μ:=vol))
      (fun _ _ => differentiableAt_const _) (fun _ _ => hd.differentiable one_ne_zero _)
    simpa using hi
  unfold div
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    change (∫ x, (innerSL ℝ (b i)) (fderiv ℝ V x (b i))) = 0
    rw [(innerSL ℝ (b i)).integral_comp_comm (int_deriv hd hc _),hh,map_zero]
  exact fun i _ => (innerSL ℝ (b i)).integrable_comp (int_deriv hd hc _)

theorem div_sum (b : OrthonormalBasis (Fin n) ℝ X) (hv : DifferentiableAt ℝ V x)
    (hw : DifferentiableAt ℝ W x) : div b (V+W) x = div b V x + div b W x := by
  simp [div,fderiv_add hv hw,inner_add_right,Finset.sum_add_distrib]

theorem div_diff (b : OrthonormalBasis (Fin n) ℝ X) (hv : DifferentiableAt ℝ V x)
    (hw : DifferentiableAt ℝ W x) : div b (V-W) x = div b V x - div b W x := by
  simp [div,fderiv_sub hv hw,inner_sub_right,Finset.sum_sub_distrib]

theorem div_smul (b : OrthonormalBasis (Fin n) ℝ X) (hf : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ V x) :
    div b (f • V) x = f x * div b V x + fderiv ℝ f x (V x) := by
  have hh : ∑ i, fderiv ℝ f x (b i) * ⟪b i,V x⟫ = fderiv ℝ f x (V x) := by
    have h := congrArg (fderiv ℝ f x) (b.sum_repr (V x))
    simpa only [map_sum,map_smul,smul_eq_mul,b.repr_apply_apply,mul_comm] using h
  unfold div
  rw [fderiv_smul hf hv,Finset.mul_sum,← hh,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪b i,f x • (fderiv ℝ V x (b i)) + fderiv ℝ f x (b i) • V x⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem continuous_div (b : OrthonormalBasis (Fin n) ℝ X) (hd : ContDiffAt ℝ 1 V x) :
    ContinuousAt (div b V) x := by
  unfold ContinuousAt div
  apply tendsto_finsetSum
  intro i _
  exact continuousAt_const.inner ((hd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

theorem Field.neg (h : Field Ω V) : Field Ω (-V) := by
  refine ⟨h.smooth.neg,h.compact.neg,?_,fun x => ?_⟩
  · simpa using h.inside
  simpa using h.bound x

theorem Bounds.compl (he : MeasurableSet E) (h : Bounds b Ω E P) :
    Bounds b Ω Eᶜ P := by
  intro V hv
  have hh := h _ hv.neg
  have hn : div b (-V) = -div b V := by
    funext x
    simp [div,inner_neg_right]
  simp only [hn,Pi.neg_apply,integral_neg] at hh
  have hs := integral_add_compl he (int_div b hv.smooth hv.compact)
  rw [div_zero b hv.smooth hv.compact] at hs
  linarith

theorem Minimal.compl (he : MeasurableSet E) (h : Minimal b Ω E) :
    Minimal b Ω Eᶜ := by
  obtain ⟨P,hP,hmin⟩ := h
  refine ⟨P,hP.compl he,?_⟩
  rintro F hf ⟨K,hK,hs,h⟩ Q hQ
  refine hmin Fᶜ hf.compl ⟨K,hK,hs,fun x hx => ?_⟩ Q (hQ.compl hf)
  simp [h x hx]

#print axioms div_zero

end NonLocalLib.Application.F5.ClassicalArea
