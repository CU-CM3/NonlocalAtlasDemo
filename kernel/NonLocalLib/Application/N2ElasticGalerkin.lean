module

public import NonLocalLib.Application.N2ElasticAction
public import NonLocalLib.Application.N2ElasticCompact
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

variable {g q g' q' : E → Lp ℝ 2 (volume : Measure E)}

theorem action_sub_left (p : Profile E k) (C A : X →L[ℝ] X)
    (h : MemLp g 2 (momentLaw E k)) (l : MemLp q 2 (momentLaw E k))
    (h' : MemLp g' 2 (momentLaw E k)) :
    action k C A (g-g') q = action k C A g q - action k C A g' q := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  simp only [action, Pi.sub_apply, integral_sub (h.integrable (by norm_num))
    (h'.integrable (by norm_num)), inner_sub_left, integral_sub
    (action_integrable A h l) (action_integrable A h' l)]
  ring

theorem action_add_left (p : Profile E k) (C A : X →L[ℝ] X)
    (h : MemLp g 2 (momentLaw E k)) (l : MemLp q 2 (momentLaw E k))
    (h' : MemLp g' 2 (momentLaw E k)) :
    action k C A (g+g') q = action k C A g q + action k C A g' q := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  simp only [action, Pi.add_apply, integral_add (h.integrable (by norm_num))
    (h'.integrable (by norm_num)), inner_add_left, integral_add
    (action_integrable A h l) (action_integrable A h' l)]
  ring

theorem action_add_right (p : Profile E k) (C A : X →L[ℝ] X)
    (h : MemLp g 2 (momentLaw E k)) (l : MemLp q 2 (momentLaw E k))
    (l' : MemLp q' 2 (momentLaw E k)) :
    action k C A g (q+q') = action k C A g q + action k C A g q' := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  simp only [action, Pi.add_apply, integral_add (l.integrable (by norm_num))
    (l'.integrable (by norm_num)), map_add, inner_add_right, integral_add
    (action_integrable A h l) (action_integrable A h l')]
  ring

theorem action_smul_left (k : ℝ → ℝ) (C A : X →L[ℝ] X) (t : ℝ) (g q : E → X) :
    action k C A (t • g) q = t * action k C A g q := by
  simp only [action, Pi.smul_apply, integral_smul, real_inner_smul_left, integral_const_mul,
    mul_add]

theorem action_smul_right (k : ℝ → ℝ) (C A : X →L[ℝ] X) (t : ℝ) (g q : E → X) :
    action k C A g (t • q) = t * action k C A g q := by
  simp only [action, Pi.smul_apply, integral_smul, map_smul,
    real_inner_smul_right, integral_const_mul, mul_add]

theorem strain_add (r : ℝ) (U V : VectorField E) :
    strain (U+V) r = strain U r + strain V r := by
  funext z
  have e : project (U+V) z = project U z + project V z := by
    simp only [project,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  simp only [strain,mixed,diff,e,map_add,Pi.add_apply,smul_sub,smul_add]
  abel

theorem strain_smul (r : ℝ) (t : ℝ) (U : VectorField E) :
    strain (t • U) r = t • strain U r := by
  funext z
  have e : project (t • U) z = t • project U z := by
    simp only [project,Pi.smul_apply,Finset.smul_sum,smul_comm t]
  simp only [strain,mixed,diff,e,map_smul,Pi.smul_apply,smul_sub,smul_comm t]

def load (f U : VectorField E) : ℝ := ∑ i, ⟪f i,U i⟫

theorem load_cont (f : VectorField E) : Continuous (load f) := by
  unfold load
  apply continuous_finsetSum
  intro i _
  exact continuous_const.inner (𝕜 := ℝ) (continuous_apply i)

theorem load_bound (f U : VectorField E) {R : ℝ} (b : ∀ i, ‖U i‖ ≤ R) :
    load f U ≤ (∑ i, ‖f i‖) * R := by
  rw [load,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (b i) (norm_nonneg _)))

def forcing (W : Submodule ℝ (VectorField E)) (f : VectorField E) :
    W →ₗ[ℝ] ℝ where
  toFun x := load f x.val
  map_add' x y := by simp [load, inner_add_right, Finset.sum_add_distrib]
  map_smul' t x := by simp [load, real_inner_smul_right, Finset.mul_sum]

def stiffness (s : MeasurableSet Ω) (p : Profile E k) (C A : X →L[ℝ] X)
    (W : Submodule ℝ (VectorField E)) (adm : ∀ U ∈ W, Admits s k r U) :
    W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => action k C A (strain x.val r) (strain y.val r))
    (fun x y z => by
      rw [Submodule.coe_add, strain_add]
      exact action_add_left p _ _ ((adm _ x.property).mem p)
        ((adm _ z.property).mem p) ((adm _ y.property).mem p))
    (fun t x y => by rw [Submodule.coe_smul_of_tower,strain_smul,action_smul_left,smul_eq_mul])
    (fun x y z => by
      rw [Submodule.coe_add, strain_add]
      exact action_add_right p _ _ ((adm _ x.property).mem p)
        ((adm _ y.property).mem p) ((adm _ z.property).mem p))
    (fun t x y => by rw [Submodule.coe_smul_of_tower,strain_smul,action_smul_right,smul_eq_mul])

structure Galerkin (k : ℝ → ℝ) (C A : X →L[ℝ] X)
    (W : Submodule ℝ (VectorField E)) (f : VectorField E) (r : ℝ) (U : VectorField E) : Prop where
  member : U ∈ W
  tested : ∀ V ∈ W, action k C A (strain U r) (strain V r) = load f V

end

variable {C A : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)}

/-- Finite-dimensional solvability in the actual moving spaces.
The proof only needs the uniform lower bound on the trial functions. -/
theorem solve (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (hr : r ∈ Ioc (0:ℝ) 1) (W : Submodule ℝ (VectorField E)) [FiniteDimensional ℝ W]
    (adm : ∀ U ∈ W, Admits o.measurableSet k r U)
    {c : ℝ} (cp : 0 < c)
    (co : ∀ U ∈ W, c * cost o.measurableSet k r U ≤ action k C A (strain U r) (strain U r))
    (f : VectorField E) : ∃! U, Galerkin k C A W f r U := by
  let M := stiffness o.measurableSet p C A W adm
  obtain ⟨R,rp,control⟩ := pivot_control o bounded p mono
  have inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have b := co _ x.property
    change c * _ ≤ M x x at b
    rw [hx,LinearMap.zero_apply] at b
    have z := nonpos_of_mul_nonpos_right b cp
    apply Subtype.ext
    funext i
    have e := (control r hr _ (adm _ x.property) i).trans (mul_nonpos_of_nonneg_of_nonpos rp.le z)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))
  have dims : finrank ℝ W = finrank ℝ (W →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
    (forcing W f)
  refine ⟨x.val, ⟨x.property,fun V hV => ?_⟩,?_⟩
  · change M x ⟨V,hV⟩ = _
    rw [hx]
    rfl
  · intro U hU
    suffices (⟨U,hU.member⟩ : W) = x from congrArg Subtype.val this
    apply inj
    rw [hx]
    exact LinearMap.ext fun y => hU.tested _ y.property

#print axioms solve

variable {W : Submodule ℝ (VectorField E)} {U f : VectorField E}

omit [Nontrivial E] in
/-- The load gives a horizon-independent bound on the physical
projected-bond energy. -/
theorem Galerkin.cost_bound {s : MeasurableSet Ω} {c R : ℝ} (piv : ∀ i, ‖U i‖ ^ 2 ≤ R * cost s k r U)
    (rp : 0 < R) (cp : 0 < c)
    (co : c * cost s k r U ≤ action k C A (strain U r) (strain U r))
    (sol : Galerkin k C A W f r U) :
    cost s k r U ≤ ((∑ i, ‖f i‖) * Real.sqrt R / c) ^ 2 := by
  have zp := cost_nonneg s k r U
  rcases zp.eq_or_lt with z | zn
  · rw [← z]
    positivity
  have est (i) : ‖U i‖ ≤ Real.sqrt R * Real.sqrt (cost s k r U) := by
    have h := Real.sqrt_le_sqrt (piv i)
    rwa [Real.sqrt_mul rp.le,Real.sqrt_sq (norm_nonneg _)] at h
  have b := co.trans ((sol.tested _ sol.member).le.trans (load_bound f U est))
  have q : Real.sqrt (cost s k r U) ≤ (∑ i, ‖f i‖) * Real.sqrt R / c := by
    rw [le_div_iff₀ cp]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr zn)
    rw [mul_comm (Real.sqrt _) c, mul_assoc c, Real.mul_self_sqrt zp, mul_assoc]
    exact b
  simpa only [Real.sq_sqrt zp] using pow_le_pow_left₀ (Real.sqrt_nonneg _) q 2

end Elastic

end NonLocalLib.Application.N2
